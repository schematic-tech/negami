#pragma once
// The two tables of walks in Section 5. Prices and costs here are integers.
#include "motion.hpp"
#include <numeric>
constexpr int frames = Motion::width;

struct Step {
    int neighbor, motion, key;
    Cost cost;
};

struct Graph {
    int size;
    Cost quota = 0;
    vector<Motion> motion;
    vector<vector<Step>> adj[2]; // outgoing, incoming
    vector<int> rank;

    explicit Graph(const Universe &u) : size(int(u.link.size())), rank(size) {
        for (auto &v : adj) v.resize(size);
        map<pair<Link, int>, int> index;
        auto add = [&](int i, int j, int t, int key) {
            int h = u.reverse[i];
            auto &e = u.link[h];
            auto [it, fresh] = index.emplace(pair{e, t}, int(motion.size()));
            if (fresh) motion.emplace_back(e, t);
            int m = it->second;
            adj[0][h].push_back({j, m, key, 0});
            adj[1][j].push_back({h, m, key, 0});
        };
        for (int k = 0; k < int(u.keys.size()); ++k) {
            auto [t, i, j] = u.keys[k];
            add(i, j, t, k);
            if (i != j) add(j, i, t, k);
        }
        // Any order works. Putting the symbols with many steps
        // first prunes more paths at the later starting symbols.
        vector<int> order(size);
        iota(order.begin(), order.end(), 0);
        auto degree = [&](int i) { return adj[0][i].size() + adj[1][i].size(); };
        stable_sort(order.begin(), order.end(),
                    [&](int i, int j) { return degree(i) > degree(j); });
        for (int i = 0; i < size; ++i) rank[order[i]] = i;
    }

    void prices(const vector<Cost> &price, Cost q) {
        quota = q;
        for (auto &v : adj)
            for (auto &list : v) {
                for (auto &e : list) e.cost = price[e.key];
                sort(list.begin(), list.end(),
                     [](auto &a, auto &b) { return tie(a.cost, a.key) < tie(b.cost, b.key); });
            }
    }

    int follow(int u, const Step &e, bool back) const {
        auto &m = motion[e.motion];
        return e.neighbor * frames + (back ? m.from[u % frames] : m.to[u % frames]);
    }
};

struct Visit {
    Record record;
    Cost cost;
    bool pending;
};

struct State {
    Cost best;
    vector<Visit> visits;
};

struct Table {
    const Graph &g;
    bool back;
    vector<State> states;
    vector<int> used;
    vector<pair<int, size_t>> work;

    Table(const Graph &graph, bool backwards) : g(graph), back(backwards), states(g.size * frames) {
        for (auto &s : states) s.best = g.quota;
    }

    void offer(int v, Record r, Cost cost) {
        auto &s = states[v];
        if (s.visits.empty()) used.push_back(v);
        s.best = min(s.best, cost);
        size_t i = 0;
        while (i < s.visits.size() && s.visits[i].record != r) ++i;
        if (i == s.visits.size())
            s.visits.push_back({r, cost, false});
        else if (cost < s.visits[i].cost)
            s.visits[i].cost = cost;
        else
            return;
        if (!s.visits[i].pending) {
            s.visits[i].pending = true;
            work.emplace_back(v, i);
        }
    }

    void fill(int root) {
        for (int v : used) {
            states[v].best = g.quota;
            states[v].visits.clear();
        }
        used.clear();
        work.clear();
        offer(root * frames, {}, 0);
        for (size_t i = 0; i < work.size(); ++i) {
            auto [u, k] = work[i];
            states[u].visits[k].pending = false;
            Visit a = states[u].visits[k];
            for (auto &e : g.adj[back][u / frames]) {
                Cost price = a.cost + e.cost;
                if (price >= g.quota / 2) break;
                if (g.rank[e.neighbor] < g.rank[root]) continue;
                int v = g.follow(u, e, back);
                // Record the step in its forward starting frame even
                // when prepending it to a walk in the backward table.
                auto &r = g.motion[e.motion].record[(back ? v : u) % frames];
                offer(v, a.record + r, price);
            }
        }
    }
};

struct Join {
    Cost cost;
    int u, v, key;
    const Visit *prefix, *suffix;
};

struct Walks {
    const Graph &g;
    Table left, right;

    explicit Walks(const Graph &graph) : g(graph), left(g, false), right(g, true) {}

    // Report every affordable join satisfying the face conditions,
    // unless the caller stops at an earlier violation.
    template <class F> bool violations(int root, F report) {
        left.fill(root);
        right.fill(root);
        for (int u : left.used) {
            auto &a = left.states[u];
            for (auto &e : g.adj[0][u / frames]) {
                if (a.best + e.cost >= g.quota) break;
                int v = g.follow(u, e, false);
                auto &b = right.states[v];
                if (a.best + e.cost + b.best >= g.quota) continue;
                for (auto &x : a.visits)
                    if (x.cost + e.cost + b.best < g.quota) {
                        auto r = x.record + g.motion[e.motion].record[u % frames];
                        for (auto &y : b.visits) {
                            Cost cost = x.cost + e.cost + y.cost;
                            if (cost < g.quota && (r + y.record).qualifies())
                                if (report(Join{cost, u, v, e.key, &x, &y})) return true;
                        }
                    }
            }
        }
        return false;
    }
};
