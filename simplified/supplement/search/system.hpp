#pragma once
#include "project.hpp"
#include <chrono>
#include <fstream>
#include <numeric>
#include <unordered_set>

// The search normalizes the face price to 12. Keep the angles of each
// row in cyclic order for choosing colours and sorted for arithmetic.
using Groups = vector<Rows>;
using Integer = Cost;
auto began = chrono::steady_clock::now();

double elapsed() { return chrono::duration<double>(chrono::steady_clock::now() - began).count(); }

struct Model {
    Universe u;
    vector<EndColours> disk;
    Graph graph;
    Groups cache;

    Model() : graph(u) {}

    Model(const Model &old, const string &rule) : u(old.u), graph(build(rule)) {
        for (const auto &s : u.extensions)
            disk.push_back(old.disk.empty() ? s.near : old.disk[s.parent]);
    }

    Graph build(const string &rule) {
        istringstream in(rule);
        u.extend(in);
        return Graph(u);
    }

    // Give each port unit weight except e (two) and the path
    // link (zero). The initial price is the sum at the two ports.
    Vector initial() const {
        auto weight = [](const Link &h) { return h.path() ? 0 : 1 + (h.a == 'e'); };
        Vector x;
        for (auto [t, i, j] : u.keys) x.push_back(weight(u.link[i]) + weight(u.link[j]));
        return x;
    }

    Vector lift(const Model &old, const Vector &x) const {
        Vector y;
        auto &parents = u.extensions;
        for (auto [t, i, j] : u.keys) {
            int h = parents[i].parent, k = parents[j].parent;
            Key key{t, min(h, k), max(h, k)};
            auto it = lower_bound(old.u.keys.begin(), old.u.keys.end(), key);
            require(it != old.u.keys.end() && *it == key, "missing parent angle");
            y.push_back(x[it - old.u.keys.begin()]);
        }
        return y;
    }

    Groups vertices(const Vector &x, int limit = 400, double margin = -1.e-7) const {
        int n = int(u.stars.size());
        Groups result(n);
#pragma omp parallel for schedule(dynamic)
        for (int i = 0; i < n; ++i) {
            vector<pair<double, Triple>> worst;
            auto &out = result[i];
            for (auto &s : u.stars[i]) {
                auto [a, b, c] = s.k;
                double y = x[a] + x[b] + x[c];
                if (y < 6. - margin) continue;
                if (limit)
                    worst.emplace_back(-y, s.k);
                else
                    out.emplace_back(s.k.begin(), s.k.end());
            }
            if (int(worst.size()) > limit) {
                nth_element(worst.begin(), worst.begin() + limit, worst.end());
                worst.resize(limit);
            }
            sort(worst.begin(), worst.end());
            for (auto &[value, t] : worst) out.emplace_back(t.begin(), t.end());
        }
        return result;
    }

    Groups walks(const Vector &x, int limit, double margin, double discount, bool sample) {
        // The walk tables also work for trial prices. Evaluate
        // them on a fine grid, leaving at least .4 per step.
        constexpr Cost unit = Cost(1) << 32;
        vector<Cost> prices;
        for (auto v : x) {
            require(isfinite(v), "nonfinite trial price");
            prices.push_back(llround(unit * clamp(v - discount, .4, 13.)));
        }
        graph.prices(prices, 2 * llround(unit * ((12. + margin) * .5)));
        Groups result(graph.size);
#pragma omp parallel
        {
            Search worker(graph);
#pragma omp for schedule(dynamic)
            for (int i = 0; i < graph.size; ++i) worker.run(i, limit, sample, result[i]);
        }
        return result;
    }

    Groups faces(const Vector &x, int limit, double margin = -1.e-7) {
        return walks(x, limit, margin, 0, limit != 0);
    }

    // Save a batch of nearly tight walks to test between searches.
    void remember(const Vector &x) { cache = walks(x, 25000, 0., .026, false); }

    Groups reprice(const Vector &x, int count = 35) const {
        Groups result(cache.size());
#pragma omp parallel for schedule(dynamic, 8)
        for (int i = 0; i < int(cache.size()); ++i) {
            auto &g = cache[i];
            vector<pair<double, int>> choices;
            for (int j = 0; j < int(g.size()); ++j) {
                double d = 0;
                for (int k : g[j]) d += x[k];
                if (d < 12. - 1e-7) choices.emplace_back(d, j);
            }
            if (int(choices.size()) > count) {
                nth_element(choices.begin(), choices.begin() + count, choices.end());
                choices.resize(count);
            }
            sort(choices.begin(), choices.end());
            for (auto [d, j] : choices) result[i].push_back(g[j]);
        }
        return result;
    }
};

struct RowHash {
    size_t operator()(const Row &row) const {
        size_t h = 1;
        for (auto k : row) h = 1000003 * h + size_t(k);
        return h;
    }
};

// A vertex row has negative coefficients. A face row has positive
// coefficients. Use a sorted multiset to remove duplicate inequalities.
struct System : Sparse {
    Rows cycles;
    unordered_set<Row, RowHash> seen;

    void append(Groups batches, bool face) {
        for (auto &batch : batches)
            for (auto &r : batch) {
                int bound = face ? 12 : -6;
                Row key = r;
                sort(key.begin(), key.end());
                key.push_back(-1);
                key.push_back(bound);
                if (!seen.insert(key).second) continue;
                for (int j = 0; j < int(r.size());) {
                    int k = j + 1;
                    while (key[k] == key[j]) ++k;
                    add(key[j], face ? k - j : j - k);
                    j = k;
                }
                finish(bound);
                cycles.push_back(std::move(r));
            }
    }

    Vector floor;

    void improve(Vector &x, double penalty, double band, int steps) const {
        Vector gap = gaps(x);
        vector<int> pos(x.size(), -1);
        for (int i = 0; i < size(); ++i)
            if (gap[i] > -band) entries(i, [&](int j, double) { pos[j] = 0; });
        Row ids;
        Vector y;
        for (int i = 0; i < int(x.size()); ++i)
            if (pos[i] == 0) {
                pos[i] = int(ids.size());
                ids.push_back(i);
                y.push_back(x[i] - floor[i]);
            }
        if (ids.empty()) return;
        Sparse data;
        for (int i = 0; i < size(); ++i)
            if (gap[i] > -band) {
                double b = rhs[i];
                entries(i, [&](int j, double a) {
                    data.add(pos[j], a);
                    b -= a * floor[j];
                });
                data.finish(b);
            }
        data.fit(y, penalty, 0., steps);
        for (size_t k = 0; k < ids.size(); ++k) x[ids[k]] = y[k] + floor[ids[k]];
    }
};

System train(Model &m, Vector &x, bool initial) {
    System c;
    // An internal side of a path uses two angles in the cubic map.
    for (auto [t, i, j] : m.u.keys)
        c.floor.push_back(m.u.link[i].path() || m.u.link[j].path() ? .61 : 1.22);
    for (size_t i = 0; i < x.size(); ++i) x[i] = max(x[i], c.floor[i]);
    int update = 0;
    for (int stage = initial ? -1 : 0; stage < (initial ? 3 : 2); ++stage) {
        if (stage < 0)
            c.append(m.faces(x, 44), true);
        else
            m.remember(x);
        for (int i = 0; i < (stage < 0 ? 26 : 17); ++i) {
            double penalty;
            if (stage < 0)
                penalty = i < 4 ? .065 : i < 10 ? .022 : .005;
            else {
                penalty = update < 6 ? .008 : update < 16 ? .002 : .00045;
                ++update;
            }
            if (c.size()) c.improve(x, penalty, .028, 217);
            c.append(m.vertices(x), false);
            c.append(stage < 0 ? m.faces(x, 46) : m.reprice(x), true);
        }
    }
    c.append(m.faces(x, 55), true);
    for (int j = 0; j < 6; ++j) {
        c.improve(x, .0004, .026, 217);
        c.append(m.vertices(x), false);
        c.append(m.reprice(x), true);
    }
    m.cache.clear();
    return c;
}
