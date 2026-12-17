// Finite planar covers and the projective plane
// Check the colours and integer prices on standard input.
#include "faces.hpp"

struct Prices {
    Cost quota;
    vector<Cost> price;

    Prices(istream &in, const Universe &u) {
        require(bool(in >> quota) && quota > 0 && quota % 2 == 0 && quota <= (Cost(1) << 48),
                "invalid quota");
        price.resize(u.keys.size());
        for (auto &v : price)
            require(bool(in >> v) && v > 0 && v <= quota && 20 * v >= quota, "invalid price");
        in >> ws;
        require(in.eof(), "trailing input");
        auto [low, high] = minmax_element(price.begin(), price.end());
        cout << "Face quota  " << quota << "\nPrice range  " << *low << ".." << *high
             << "\nLength bound below quota  " << (quota - 1) / *low << '\n';
    }

    void check_vertices(const Universe &u) const {
        Cost maxprice = 0;
        for (auto &rows : u.stars)
            for (auto &s : rows) {
                auto [a, b, c] = s.k;
                maxprice = max(maxprice, price[a] + price[b] + price[c]);
            }
        cout << "Largest star sum " << maxprice << endl;
        require(maxprice <= quota / 2, "vertex excess");
    }
};

bool check_faces(const Graph &g) {
    int failures = 0;
#pragma omp parallel reduction(+ : failures)
    {
        Walks walks(g);
#pragma omp for schedule(dynamic)
        for (int s = 0; s < g.size; ++s)
            if (walks.violations(s, [](Join) { return true; })) ++failures;
    }
    return failures == 0;
}

int main() try {
    ios::sync_with_stdio(false);
    Universe u(cin);
    Prices a(cin, u);
    a.check_vertices(u);
    Graph g(u);
    g.prices(a.price, a.quota);
    cout << flush;
    require(check_faces(g), "qualifying closed walk below the quota");
    cout << "No qualifying face below " << g.quota << "\nVerified\n";
} catch (const exception &e) {
    cerr << "Verification failed: " << e.what() << '\n';
    return 1;
}
