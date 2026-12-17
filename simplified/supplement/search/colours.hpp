#pragma once
#include "system.hpp"

// A row of the system lists angles cyclically. Recover the outgoing
// views, allowing either orientation when both are possible.
Rows orientations(const Universe &a, const Row &r, const Row &across) {
    Rows paths;
    auto first = a.keys[r.front()];
    for (int start : {first.a, first.b}) {
        int current = start;
        Row path;
        for (int k : r) {
            auto [t, i, j] = a.keys[k];
            if (i != current && j != current) break;
            path.push_back(i == current ? j : i);
            current = across[path.back()];
        }
        if (path.size() == r.size() && current == start) paths.push_back(std::move(path));
        if (first.a == first.b) break;
    }
    return paths;
}

using Pair = pair<int, int>;
using Counts = map<Pair, double>;

// Each of the most violated rows votes for pairs of consecutive angles
// at a link, weighted by the amount by which the inequality fails.
struct Pairs {
    vector<Counts> face, vertex;

    Pairs(const Model &m, const System &c, const Vector &x)
        : face(m.u.link.size()), vertex(m.u.link.size()) {
        require(c.size() > 0, "no inequalities");
        auto gap = c.gaps(x);
        auto top = gap;
        int p = min(20, c.size() - 1);
        nth_element(top.begin(), top.begin() + p, top.end(), greater<double>());
        double cap = max(1e-10, 3 * top[p]);
        for (double &v : gap) v = clamp(v, 0., cap);
        double cutoff = .001 * *max_element(gap.begin(), gap.end());
        Row ids;
        for (int i = 0; i < int(gap.size()); ++i)
            if (gap[i] > cutoff) ids.push_back(i);
        stable_sort(ids.begin(), ids.end(), [&](int i, int j) { return gap[i] > gap[j]; });
        if ((int)ids.size() > 3500) ids.resize(3500);
        double total = 0;
        for (int i : ids) total += gap[i];
        for (int i : ids) {
            bool walk = c.rhs[i] > 0;
            auto &table = walk ? face : vertex;
            auto &across = walk ? m.u.reverse : m.u.mirror;
            auto &r = c.cycles[i];
            auto paths = orientations(m.u, r, across);
            require(!paths.empty(), "inconsistent angle cycle");
            double w = gap[i] / (total * paths.size());
            w = round(w * 1.e12) * 1.e-12;
            for (auto &path : paths)
                for (int j = 0; j < int(r.size()); ++j) {
                    int k = path[j], a = r[j], b = r[(j + 1) % r.size()];
                    table[k][{a, b}] += w;
                    table[across[k]][{b, a}] += w;
                }
        }
    }
};

// Label the four views of a link as in (4.2):
//    A ----- B
//    C ----- D
// Fix a class X of angles at A. A joint distribution with the four
// given pair counts could assign at most min(count(X,b),count(b,d))
// to (X,b,d). Sum over b, and take the smaller of this bound and
// the analogous bound through C. A shortfall suggests a split.
using Split = tuple<double, int, int, int>;

vector<Split> deficits(const Universe &u, const Pairs &p, const vector<Row> &cats) {
    vector<Split> result;
    using Mass = map<int, double>;
    for (int k = 0; k < int(u.link.size()); ++k) {
        auto &ab = p.face[k], &cd = p.face[u.mirror[k]];
        auto &ac = p.vertex[k], &bd = p.vertex[u.reverse[k]];
        if (ab.size() < 2 || ac.empty()) continue;
        double preference = 1.;
        for (int l = 0; l < int(cats.size()); ++l, preference *= .9) {
            auto category = [&](int index) {
                auto [t, a, b] = u.keys[index];
                return t * int(u.link.size() + 1) + cats[l][k == a ? b : a];
            };
            map<int, Mass> B, C;
            for (auto [v, w] : ab) B[category(v.first)][v.second] += w;
            for (auto [v, w] : ac) C[category(v.first)][v.second] += w;
            if (B.size() < 2) continue;
            auto bound = [](const Mass &x, const Counts &edges) {
                Mass possible;
                for (auto [v, w] : edges)
                    if (auto it = x.find(v.first); it != x.end())
                        possible[v.second] += min(it->second, w);
                return possible;
            };
            for (auto &[label, at_b] : B) {
                auto row = bound(at_b, bd), col = bound(C[label], cd);
                double gap = 0.;
                for (auto [v, w] : at_b) gap += w;
                for (auto [d, r] : row) gap -= min(r, col[d]);
                if (gap > 1.e-8) result.emplace_back(-round(1.e12 * gap * preference), k, l, label);
            }
        }
    }
    sort(result.begin(), result.end());
    return result;
}

// Write only the nonzero entries of a colour function.
template <class F> string rule(const Universe &u, F value) {
    map<Key, int> positions;
    for (auto [t, i, j] : u.keys) {
        if (int v = value(t, i, j)) positions.emplace(Key{t, i, j}, v);
        if (int v = value(t, j, i)) positions.emplace(Key{t, j, i}, v);
    }
    require(!positions.empty(), "no useful colour found");
    ostringstream out;
    out << positions.size() << '\n';
    for (auto &[k, v] : positions) out << k.t << ' ' << k.a << ' ' << k.b << ' ' << v << '\n';
    return out.str();
}

// Begin by recording nearby features of each of the three link types.
string first_rule(const Universe &u) {
    return rule(u, [&](int t, int i, int j) {
        auto &h = u.link[i], &k = u.link[j];
        if (h.path() && h.code > 0) return 0;
        switch (h.a) {
        case 'p':
            return k.code; // switch on the adjacent M edge
        case 'q':
            return k.code >= 2 ? k.code - 1 : 0; // bend with or without a dot
        case 'm':
            return k.ordinary() ? 0 : (k.b == 'y' ? 1 : 2);
        case 'y':
        case 'e':
            // Look across this side of the disk.
            if (k.path()) return k.b == 'p' ? 2 : int(k.run() > 0);
            return k.a == 'e' ? 2 : int(t == dotted);
        default:
            return 0;
        }
    });
}

string refine(const Model &m, const System &c, const Vector &x, bool coarse) {
    auto &u = m.u;
    // Group the neighbouring symbols at successively finer resolutions.
    vector<Row> categories;
    for (int r = coarse ? 0 : 2; r <= (coarse ? 1 : 2); ++r) {
        map<tuple<char, char, int, EndColours, int, int>, int> classes;
        Row ids;
        for (int i = 0; i < int(u.link.size()); ++i) {
            auto h = u.link[i];
            auto code = make_tuple(h.a, h.b, h.code, r ? m.disk[i] : EndColours{}, r == 2 ? h.x : 0,
                                   r == 2 ? h.y : 0);
            ids.push_back(classes.emplace(code, int(classes.size())).first->second);
        }
        categories.push_back(std::move(ids));
    }
    Row exact(u.link.size());
    iota(exact.begin(), exact.end(), 0);
    categories.push_back(std::move(exact));

    // Select at most one split per link, in any of its four views.
    vector<bool> used(u.link.size());
    vector<Pair> codes(u.link.size(), {-1, -1});
    int budget = coarse ? 39 : 26;
    for (auto &[score, k, l, v] : deficits(u, Pairs(m, c, x), categories)) {
        int h = min({k, u.reverse[k], u.mirror[k], u.mirror[u.reverse[k]]});
        if (used[h]) continue;
        used[h] = true;
        codes[k] = {l, v};
        if (!--budget) break;
    }
    return rule(u, [&](int t, int i, int j) {
        auto [level, v] = codes[i];
        return level >= 0 && t * int(u.link.size() + 1) + categories[level][j] == v;
    });
}
