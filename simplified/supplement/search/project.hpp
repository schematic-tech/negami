#pragma once
#include "walks.hpp"
#include <cmath>
#include <numeric>
using Vector = vector<double>;

struct Sparse {
    Row start{0}, index;
    Vector value, rhs;

    void add(int j, double v) {
        index.push_back(j);
        value.push_back(v);
    }

    void finish(double bound) {
        start.push_back(int(index.size()));
        rhs.push_back(bound);
    }

    int size() const { return int(rhs.size()); }

    template <class F> void entries(int i, const F &f) const {
        for (int a = start[i]; a < start[i + 1]; ++a) f(index[a], value[a]);
    }

    Vector gaps(const Vector &x) const {
        Vector r(rhs);
        for (int i = 0; i < size(); ++i) {
            double d = 0;
            entries(i, [&](int j, double w) { d += w * x[j]; });
            r[i] -= d;
        }
        return r;
    }

    // Accelerated projected gradient for the sum of squared violations.
    // The penalty keeps the result close to the starting prices.
    void fit(Vector &x, double penalty, double floor, int steps) const {
        const Vector start_point = x;
        Vector y = x, gradient(x.size()), step(x.size(), .5 + penalty);
        // For each row, bound the square of its change by the number
        // of terms times the sum of the squares of the changes.
        for (int i = 0; i < size(); ++i)
            entries(i, [&](int j, double a) { step[j] += a * a * (start[i + 1] - start[i]); });
        for (double &d : step) d = 1.7 / d;
        double last = numeric_limits<double>::infinity();
        int age = 0;
        for (int it = 0; it < steps; ++it) {
            double loss = 0;
            for (size_t j = 0; j < x.size(); ++j) {
                double change = y[j] - start_point[j];
                gradient[j] = penalty * change;
                loss += gradient[j] * change;
            }
            for (int i = 0; i < size(); ++i) {
                double r = -rhs[i];
                entries(i, [&](int j, double a) { r += a * y[j]; });
                if (r >= 0.) continue;
                loss += r * r;
                entries(i, [&](int j, double a) { gradient[j] += r * a; });
            }
            require(isfinite(loss), "nonfinite residual");
            if (loss < 1.e-17) break;
            if (loss > last * 1.00001) age = 0;
            last = loss;
            double beta = age / (3. + age);
            ++age;
            for (size_t j = 0; j < x.size(); ++j) {
                double next = max(floor, y[j] - gradient[j] * step[j]);
                y[j] = next + beta * (next - x[j]);
                x[j] = next;
            }
        }
    }

    // For rounding, project onto the half spaces cyclically. Between
    // full passes revisit the rows that were close to the boundary.
    void project(Vector &y, const Vector &scale, double eps) const {
        Row order(size()), active;
        iota(order.begin(), order.end(), 0);
        Vector inv(size());
        for (int i = 0; i < size(); ++i) {
            double d = 0;
            entries(i, [&](int j, double a) { d += a * a * scale[j]; });
            inv[i] = 1.88 / d;
        }
        for (int k = 0; k < 4000; ++k) {
            bool full = k % 6 == 0;
            if (full) active.clear();
            double worst = 0;
            for (int i : full ? order : active) {
                double d = rhs[i];
                entries(i, [&](int j, double a) { d -= a * y[j]; });
                if (full && d > -3 * eps) active.push_back(i);
                if (d <= 0) continue;
                worst = max(worst, d);
                double u = d * inv[i];
                entries(i, [&](int j, double a) { y[j] += u * a * scale[j]; });
            }
            if (full && worst < eps) break;
        }
    }
};
