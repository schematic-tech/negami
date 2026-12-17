#pragma once
#include "map.hpp"

// A marked face records counts and a subset of the eight triples.
// The bits of a triple specify the choice within each of the three parts.
// Count corners up to four for the test when all six dot counts vanish.
// In the integer check a join has at most 19 steps of at most
// five corners each. The six counts and the mask each fit in a byte.
struct Record {
    array<uint8_t, 6> count{};
    uint8_t triples = 0, corners = 0;
    bool operator==(const Record &) const = default;

    Record operator+(const Record &b) const {
        Record r;
        r.corners = min(4, corners + b.corners);
        r.triples = triples | b.triples;
        for (int i = 0; i < 6; ++i) r.count[i] = count[i] + b.count[i];
        return r;
    }

    bool qualifies() const {
        if (count == array<uint8_t, 6>{}) return corners == 4;
        int total = count[0] + count[1];
        if (total == 0 || total != count[2] + count[3] || total != count[4] + count[5])
            return false;
        auto has = [](int t, int i) { return ((t >> (i / 2)) & 1) == (i % 2); };
        for (int i = 0; i < 6; ++i) {
            for (int j = 0; j < 6; ++j)
                if (count[i] < count[j]) {
                    bool ok = false;
                    for (int t = 0; t < 8; ++t)
                        if ((triples & (1 << t)) && has(t, i) && !has(t, j)) ok = true;
                    if (!ok) return false;
                }
        }
        return true;
    }
};

struct Motion {
    static constexpr int width = 48;
    int to[width], from[width];
    Record record[width];

    Motion(const Link &link, int t) {
        // Each step reads one link and then the turn at its destination.
        using Frame = array<int, 3>;
        map<Frame, int> number;
        for (int a = 0; a < 6; ++a)
            for (int b = 0; b < 6; ++b)
                for (int c = 0; c < 6; ++c)
                    if (a / 2 != b / 2 && b / 2 != c / 2 && c / 2 != a / 2)
                        number.emplace(Frame{a, b, c}, int(number.size()));
        require(number.size() == width && number.at({0, 2, 4}) == 0, "frame numbering");
        fill_n(from, width, -1);
        for (auto [frame, i] : number) {
            auto [a, b, c] = frame;
            Record &r = record[i];
            auto corner = [&](bool bend, bool dot) {
                r.corners = min(4, r.corners + 1);
                if (dot) ++r.count[b];
                if (bend)
                    tie(a, b, c) = tuple{b, a ^ 1, c ^ 1};
                else
                    tie(a, b, c) = tuple{b, c, a};
            };
            if (link.path()) {
                for (int j = 0; j < link.run(); ++j) corner(false, true);
                if (link.code > 0) {
                    int triple = 0;
                    for (int v : {a, b, c}) triple |= (v % 2) << (v / 2);
                    r.triples = 1 << triple;
                }
            } else if (link.ordinary()) {
                if (link.x >= 0) corner(false, link.x);
                if (link.code) c ^= 1;
                if (link.y >= 0) corner(false, link.y);
            } else
                corner(link.code >= 2, link.code % 2);
            if (t != skip) corner(false, t == dotted);
            int j = number.at({a, b, c});
            require(from[j] == -1, "motion is not invertible");
            to[i] = j;
            from[j] = i;
        }
    }
};
