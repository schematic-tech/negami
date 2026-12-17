#pragma once
// The five vertex lists of Section 3 and the colour extension of Section 5.
#include <algorithm>
#include <array>
#include <compare>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using Cost = long long;
using EndColours = array<int, 2>;
using Triple = array<int, 3>;

void require(bool ok, const char *message) {
    if (!ok) throw runtime_error(message);
}

enum Turn { skip, plain, dotted };

struct Shape {
    string ports;
    Triple turns;
};

const Shape shapes[] = {{"yyy", {skip, skip, skip}},
                        {"yyy", {dotted, dotted, dotted}},
                        {"yep", {skip, skip, skip}},
                        {"lmm", {skip, skip, plain}},
                        {"dmm", {skip, skip, dotted}}};

// On path links p denotes P_e and q denotes P_y. The data attached
// to a view always concern the side selected in that view.
struct Link {
    char a, b;
    int code;           // short edge: 2*bend + dot. M: switch. Path link: r.
    int x = -1, y = -1; // dot bits at e ends of an edge of M
    auto operator<=>(const Link &) const = default;

    bool path() const { return a == 'p' || a == 'q'; }

    bool ordinary() const { return a == 'e' || a == 'm'; }

    int run() const { return code + (a == 'q' && b == 'q'); }

    Link reversed() const { return {b, a, code, y, x}; }

    Link other() const {
        auto swap_port = [](char c) { return c == 'p' ? 'q' : 'p'; };
        if (path()) return {swap_port(a), swap_port(b), code};
        if (ordinary()) return {a, b, code, x < 0 ? -1 : 1 - x, y < 0 ? -1 : 1 - y};
        if (a == 'd' || b == 'd') return *this;
        return {a, b, code ^ 1};
    }
};

vector<Link> initial_links() {
    vector<Link> v;
    for (char a : string("yld"))
        for (char b : string("yld")) {
            if (a == 'd' && b == 'd') continue;
            for (int bend : {0, 1})
                for (int mark : {0, 1})
                    if (!mark || (a != 'd' && b != 'd')) v.push_back({a, b, 2 * bend + mark});
        }
    for (int x : {-1, 0, 1})
        for (int y : {-1, 0, 1})
            for (int change : {0, 1})
                v.push_back({x < 0 ? 'm' : 'e', y < 0 ? 'm' : 'e', change, x, y});
    for (char a : string("pq"))
        for (char b : string("pq"))
            for (int r = 0; r <= 3; ++r) v.push_back({a, b, r});
    sort(v.begin(), v.end());
    return v;
}

struct Key {
    int t, a, b;
    auto operator<=>(const Key &) const = default;
};

struct Hash {
    size_t operator()(const Key &k) const { return (size_t(k.t) * 100003 + k.a) * 100003 + k.b; }
};

struct Extension {
    int parent;
    EndColours near, far;
    auto operator<=>(const Extension &) const = default;
};

struct Star {
    Triple h, k; // three outward symbols and three angle indices
};

struct Universe {
    vector<Link> link = initial_links();
    vector<int> reverse, mirror;
    vector<Extension> extensions;
    vector<Key> keys;
    vector<vector<Star>> stars;

    // The turn before port i sees the other side of port i-1.
    // Collect only angles which occur in a complete assignment.
    void number() {
        unordered_map<Key, int, Hash> table;
        size_t count = 0;
        for (size_t j = 0; j < stars.size(); ++j) {
            auto &turns = shapes[j].turns;
            count += stars[j].size();
            for (auto &s : stars[j])
                for (int i = 0; i < 3; ++i) {
                    int a = mirror[s.h[(i + 2) % 3]], b = s.h[i];
                    Key k{turns[i], min(a, b), max(a, b)};
                    require(table.size() < size_t(numeric_limits<int>::max()), "large angle table");
                    s.k[i] = table.try_emplace(k, int(table.size())).first->second;
                }
        }
        // Number the keys lexicographically, independently of the hash table.
        keys.clear();
        for (auto &[key, id] : table) keys.push_back(key);
        sort(keys.begin(), keys.end());
        vector<int> remap(keys.size());
        for (int i = 0; i < int(keys.size()); ++i) remap[table.at(keys[i])] = i;
        for (auto &rows : stars)
            for (auto &s : rows)
                for (int &i : s.k) i = remap[i];
        cout << "  " << link.size() << " symbols, " << keys.size() << " angles, " << count
             << " vertex assignments" << endl;
    }

    Universe() {
        map<Link, int> rank;
        for (int i = 0; i < int(link.size()); ++i) rank.emplace(link[i], i);
        for (auto &h : link) {
            reverse.push_back(rank.at(h.reversed()));
            mirror.push_back(rank.at(h.other()));
        }
        for (auto &shape : shapes) {
            auto &rows = stars.emplace_back();
            vector<int> choices[3];
            for (int j = 0; j < 3; ++j)
                for (int i = 0; i < int(link.size()); ++i)
                    if (link[i].a == shape.ports[j]) choices[j].push_back(i);
            for (int a : choices[0])
                for (int b : choices[1])
                    for (int c : choices[2]) rows.push_back({{a, b, c}, {}});
        }
        cout << "Initial";
        number();
    }

    void extend(istream &in) {
        int n;
        require(bool(in >> n) && n >= 0, "bad colour count");
        vector<EndColours> colours(keys.size());
        for (int i = 0; i < n; ++i) {
            int t, a, b, v;
            require(bool(in >> t >> a >> b >> v) && v > 0, "bad colour");
            Key key{t, min(a, b), max(a, b)};
            auto it = lower_bound(keys.begin(), keys.end(), key);
            require(it != keys.end() && *it == key, "unknown angle");
            auto &c = colours[it - keys.begin()][a > b];
            require(c == 0, "duplicate colour");
            c = v;
        }
        auto value = [&](int k, int h) { return colours[k][h != keys[k].a]; };
        auto marks = [&](const Star &s, int i) {
            int h = s.h[i];
            return EndColours{value(s.k[i], h), value(s.k[(i + 1) % 3], mirror[h])};
        };

        // The keys of options[h] form P(h). Include both choices of side.
        vector<map<EndColours, vector<int>>> options(link.size());
        for (auto &rows : stars)
            for (auto &s : rows)
                for (int i = 0; i < 3; ++i) {
                    auto [a, b] = marks(s, i);
                    int h = s.h[i];
                    options[h][{a, b}];
                    options[mirror[h]][{b, a}];
                }
        // Each near pair has one extension for each possible far pair.
        extensions.clear();
        vector<Link> next;
        map<Extension, int> rank;
        for (int h = 0; h < int(link.size()); ++h)
            for (auto &[a, v] : options[h])
                for (auto &[b, w] : options[reverse[h]]) {
                    require(next.size() < size_t(numeric_limits<int>::max() / 48),
                            "large frame table");
                    int k = int(next.size());
                    extensions.push_back({h, a, b});
                    rank.emplace(extensions.back(), k);
                    v.push_back(k);
                    next.push_back(link[h]);
                }
        vector<int> r, m;
        for (auto &[h, a, b] : extensions) {
            r.push_back(rank.at({reverse[h], b, a}));
            m.push_back(rank.at({mirror[h], {a[1], a[0]}, {b[1], b[0]}}));
        }
        // The three far pairs can be chosen independently.
        for (auto &rows : stars) {
            vector<Star> data;
            for (auto &s : rows) {
                auto children = [&](int i) -> const vector<int> & {
                    return options[s.h[i]].at(marks(s, i));
                };
                auto &I = children(0), &J = children(1), &K = children(2);
                for (int a : I)
                    for (int b : J)
                        for (int c : K) data.push_back({{a, b, c}, {}});
            }
            rows.swap(data);
        }
        link.swap(next);
        reverse.swap(r);
        mirror.swap(m);
        cout << n << " colours";
        number();
    }

    explicit Universe(istream &in) : Universe() {
        int rounds;
        require(bool(in >> rounds) && rounds >= 0 && rounds <= 64, "bad round count");
        while (rounds--) extend(in);
    }
};
