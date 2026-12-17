#pragma once
// Recover price inequalities during the search. The checker only
// needs to decide whether a violation exists.
#include "../faces.hpp"
#include <memory>
#include <sstream>
using Row = vector<int>;
using Rows = vector<Row>;

// Trace predecessors of a table entry. cap is a strict upper bound
// on the remaining price, decreased at each recursive call.
template <class F>
bool trace(const Table &t, int u, const Visit &a, Cost cap, Row &path, const F &visit) {
    if (a.cost == 0) return visit(cap);
    auto &g = t.g;
    for (auto &e : g.adj[!t.back][u / frames]) {
        if (e.cost >= cap) break;
        int v = g.follow(u, e, !t.back);
        auto &s = t.states[v];
        if (s.best + e.cost >= cap) continue;
        auto &r = g.motion[e.motion].record[(t.back ? u : v) % frames];
        for (auto &p : s.visits)
            if (p.cost + e.cost < cap && p.record + r == a.record) {
                path.push_back(e.key);
                bool stop = trace(t, v, p, cap - e.cost, path, visit);
                path.pop_back();
                if (stop) return true;
            }
    }
    return false;
}

struct Search {
    Walks walks;

    explicit Search(const Graph &g) : walks(g) {}

    void run(int root, int limit, bool sample, Rows &rows) {
        vector<Join> todo;
        walks.violations(root, [&](Join j) {
            todo.push_back(j);
            return false;
        });
        if (limit && int(todo.size()) > limit) {
            stable_sort(todo.begin(), todo.end(), [](auto a, auto b) { return a.cost < b.cost; });
            todo.resize(limit);
        }
        Row pre, post;
        for (auto [d, u, v, key, a, b] : todo) {
            // For sampling take just one cheapest representative.
            Cost gap = sample ? 1 : walks.g.quota - d;
            trace(walks.left, u, *a, a->cost + gap, pre, [&](Cost rest) {
                return trace(walks.right, v, *b, b->cost + rest, post, [&](Cost) {
                    Row z(pre.rbegin(), pre.rend());
                    z.push_back(key);
                    z.insert(z.end(), post.begin(), post.end());
                    rows.push_back(std::move(z));
                    return sample || (limit && int(rows.size()) >= limit);
                });
            });
            if (limit && int(rows.size()) >= limit) break;
        }
    }
};
