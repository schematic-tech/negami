#pragma once
#include "system.hpp"

// Find likely equations among A x >= b. In the homogeneous matrix
// B = [A, -b/6], a nonnegative dependence forces all rows in its
// support to be tight. First peel columns that have only one sign.
Row equations(const System &c, int n) {
    Row selected(c.size());
    iota(selected.begin(), selected.end(), 0);
    for (;;) {
        vector<unsigned char> sign(n);
        for (int i : selected) c.entries(i, [&](int j, double v) { sign[j] |= v > 0 ? 1 : 2; });
        auto first = remove_if(selected.begin(), selected.end(), [&](int i) {
            for (int a = c.start[i]; a < c.start[i + 1]; ++a)
                if (sign[c.index[a]] != 3) return true;
            return false;
        });
        if (first == selected.end()) break;
        selected.erase(first, selected.end());
    }
    if (selected.empty()) return {};
    // Use one coordinate for each remaining price and one for the scale.
    Row id(n, -1);
    int k = 0;
    for (int i : selected) c.entries(i, [&](int j, double) { id[j] = 0; });
    for (int &v : id)
        if (v == 0) v = k++;
    Sparse B;
    for (int i : selected) {
        c.entries(i, [&](int j, double a) { B.add(id[j], a); });
        B.add(k, -c.rhs[i] / 6.);
        B.finish(1);
    }

    // Seek B z >= 1 on the remaining rows and B z = 0 on rows
    // already marked. At a least-squares minimum the residuals give
    // a row dependence. On unmarked rows the weights are nonnegative.
    // This is numerical guidance only. The integer tests decide success.
    Vector z(k + 1);
    Row chosen;
    int m = B.size();
    for (int it = 0; it < 20; ++it) {
        B.fit(z, 0., -1.e12, 800);
        auto r = B.gaps(z);
        double high = 0.;
        for (int i = 0; i < m; ++i)
            if (B.rhs[i]) high = max(high, r[i]);
        size_t before = chosen.size();
        for (int i = 0; i < m; ++i)
            if (B.rhs[i] && r[i] > max(.028, .028 * high)) {
                chosen.push_back(selected[i]);
                B.rhs[i] = 0;
                B.entries(i, [&](int j, double v) { B.add(j, -v); });
                B.finish(0);
            }
        if (chosen.size() == before) break;
    }
    sort(chosen.begin(), chosen.end());
    return chosen;
}

using Terms = map<int, double>;

// Sparse Gaussian elimination. Reduce each equation by the previous
// pivots, then choose a new pivot. Prefer a unit coefficient in a
// column occurring in few equations.
struct Equation {
    Terms row;
    double rhs;
    int pivot;
};

vector<Equation> eliminate(const System &c, const Row &eq, int n) {
    Row count(n), where(n, -1);
    for (int i : eq) c.entries(i, [&](int j, double) { ++count[j]; });
    vector<Equation> result;
    for (int i : eq) {
        Terms row;
        c.entries(i, [&](int j, double a) { row[j] = a; });
        double rhs = c.rhs[i];
        for (;;) {
            int r = -1;
            for (auto [j, a] : row)
                if (where[j] >= 0 && (r < 0 || where[j] < r)) r = where[j];
            if (r < 0) break;
            auto &p = result[r];
            double t = row.at(p.pivot);
            row.erase(p.pivot);
            rhs -= t * p.rhs;
            for (auto [j, a] : p.row) {
                row[j] -= t * a;
                if (abs(row[j]) < 1.e-10) row.erase(j);
            }
        }
        if (row.empty()) {
            require(abs(rhs) < 1.e-6, "conflicting trial equations");
            continue;
        }
        auto rank = [&](auto &entry) {
            auto [j, a] = entry;
            return tuple{abs(a) != 1., count[j], -abs(a), j};
        };
        auto it = min_element(row.begin(), row.end(),
                              [&](auto &a, auto &b) { return rank(a) < rank(b); });
        auto [j, v] = *it;
        where[j] = int(result.size());
        row.erase(it);
        for (auto &[k, a] : row) a /= v;
        result.push_back({std::move(row), rhs / v, j});
    }
    return result;
}

constexpr Integer grid = 8192;

struct Space {
    Vector constant;
    vector<Terms> coefficient;

    Space(const System &c, int n) : constant(n), coefficient(n) {
        auto eq = equations(c, n);
        auto ops = eliminate(c, eq, n);
        cout << "  " << eq.size() << " equations, " << ops.size() << " pivots" << endl;
        // Express the full vector of prices in terms of its free entries.
        for (int j = 0; j < n; ++j) coefficient[j][j] = 1.;
        for (auto it = ops.rbegin(); it != ops.rend(); ++it) {
            int j = it->pivot;
            constant[j] = it->rhs;
            auto &row = coefficient[j];
            row.clear();
            for (auto [u, f] : it->row) {
                constant[j] -= f * constant[u];
                for (auto [v, a] : coefficient[u]) row[v] -= f * a;
            }
        }
    }

    Integer round_prices(const System &c, Vector &x, vector<Integer> &z) const {
        int n = int(x.size());
        Vector anchor = constant;
        for (int j = 0; j < n; ++j)
            for (auto [k, a] : coefficient[j]) anchor[j] += a * x[k];
        // Leave space for rounding any free entry to a nearby grid point.
        Sparse constraints;
        Vector weight(n);
        auto append = [&](const Terms &terms, double target) {
            // Elimination can leave tiny residues on an identically
            // zero row. Do not project along such directions.
            double norm = 0;
            for (auto [i, v] : terms)
                if (abs(v) > 1.e-8) {
                    constraints.add(i, v);
                    norm += abs(v);
                    weight[i] += v * v;
                }
            if (norm)
                constraints.finish(target + 0.75 * norm / double(grid));
            else
                require(target < 1.e-7, "inconsistent trial subspace");
        };
        for (int a = 0; a < c.size(); ++a) {
            Terms terms;
            double target = c.rhs[a];
            c.entries(a, [&](int j, double f) {
                target -= f * anchor[j];
                for (auto [i, v] : coefficient[j]) terms[i] += v * f;
            });
            append(terms, target);
        }
        for (int j = 0; j < n; ++j) append(coefficient[j], c.floor[j] - .01 - anchor[j]);
        for (double &v : weight) v = 1. / sqrt(max(1., v));
        Vector delta(n);
        constraints.project(delta, weight, .02 / grid);
        for (int k = 0; k < n; ++k) delta[k] += x[k];
        // Round the free entries, then evaluate the dependent prices.
        Vector snapped(n);
        int factor = 1;
        for (int j = 0; j < n; ++j) {
            double y = constant[j], p = grid * y;
            for (auto [k, a] : coefficient[j]) {
                y += a * delta[k];
                p += a * nearbyint(grid * delta[k]);
            }
            require(isfinite(y) && p >= 1 && p <= 12. * grid, "prices out of range");
            x[j] = y;
            snapped[j] = p;
            if (abs(p - round(p)) > 1.e-5) factor = 2;
        }
        // A pivot can introduce halves. The tests will catch any
        // violations left by rounding.
        for (double p : snapped) z.push_back(llround(factor * p));
        return factor * grid;
    }
};
