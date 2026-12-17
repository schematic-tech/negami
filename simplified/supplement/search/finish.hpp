#pragma once
#include "round.hpp"

int failures(const System &c, const vector<Integer> &z, Integer scale) {
    int bad = 0;
    for (int i = 0; i < c.size(); ++i) {
        Integer total = 0;
        for (int j : c.cycles[i]) total += z[j];
        Integer rhs = Integer(c.rhs[i]) * scale;
        if ((rhs > 0 ? total : -total) < rhs) ++bad;
    }
    return bad;
}

// Test the rounded point and add violations, including nearby rows on
// the first passes. Once the trial solution satisfies the stored rows
// we try to reuse its coordinates. A failure requires a new basis.
void finish(Model &m, System &c, Vector x, const string &spec, const string &output) {
    unique_ptr<Space> space;
    bool refresh = true;
    for (int it = 0; it < 12; ++it) {
        if (refresh) space = make_unique<Space>(c, x.size());
        vector<Integer> z;
        Integer scale = space->round_prices(c, x, z);
        refresh = failures(c, z, scale) > 0;
        auto gap = c.gaps(x);
        if (*max_element(gap.begin(), gap.end()) > .22) throw runtime_error("not close");
        Vector trial(z.size());
        for (int i = 0; i < int(z.size()); ++i) trial[i] = double(z[i]) / scale;
        double margin = it < 3 ? .0002 : -.25 / scale;
        c.append(m.vertices(trial, 0, margin), false);
        c.append(m.faces(trial, 0, margin), true);
        require(c.size() < 1400000, "large set of inequalities");
        int bad = failures(c, z, scale);
        cout << "  Pass " << it + 1 << ", " << c.size() << " rows, " << bad << " violations, scale "
             << scale << " time " << elapsed() << endl;
        if (bad == 0) {
            require(20 * *min_element(z.begin(), z.end()) >= 12 * scale, "small angle price");
            ofstream out(output);
            out << spec << 12 * scale << '\n';
            for (auto price : z) out << price << '\n';
            out.close();
            require(bool(out), "cannot write candidate");
            return;
        }
    }
    throw runtime_error("no candidate found on this pass");
}
