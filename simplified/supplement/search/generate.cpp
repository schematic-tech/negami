// Construct colour functions and prices without any input tables.
// The separate checker reads only the resulting integers.
#include "colours.hpp"
#include "finish.hpp"

int main(int argc, char **argv) try {
    require(argc == 2, "missing result path");
    Model initial;
    string colours = first_rule(initial.u);
    auto current = make_unique<Model>(initial, colours);
    Vector x = current->initial();
    auto cuts = train(*current, x, true);
    for (int round = 1; round <= 11; ++round) {
        string rule = refine(*current, cuts, x, round <= 3);
        colours += rule;
        auto next = make_unique<Model>(*current, rule);
        x = next->lift(*current, x);
        current = std::move(next);
        cuts = train(*current, x, false);
        auto gaps = cuts.gaps(x);
        double loss = 0.;
        for (double v : gaps)
            if (v > 0) loss += v * v;
        cout << "  Norm of residuals " << sqrt(loss) << " after " << int(elapsed()) << "s" << endl;
        if (sqrt(loss) > .021) continue;
        try {
            System work = cuts;
            finish(*current, work, x, to_string(round + 1) + "\n" + colours, argv[1]);
            return 0;
        } catch (const runtime_error &e) {
            cerr << "  " << e.what() << '\n';
        }
    }
    throw runtime_error("no integer assignment found");
} catch (const exception &e) {
    cerr << "Search failed: " << e.what() << '\n';
    return 1;
}
