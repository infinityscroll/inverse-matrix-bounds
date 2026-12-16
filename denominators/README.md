# Binary determinants, exact denominators and color counts

[Companion to the main paper](../README.md) · 16 December 2026. Start with [the paper](output/denominators.pdf). For the key input see [the inverse bound](../cyclic/output/cyclic.pdf), Theorem 5.1.

## What changes

Theorem 1.1 simultaneously prescribes the determinant, the exact denominator, nonnegative row sums of the inverse, and a row sum of exactly 1/m. The additive loss in order is at most (1/2+o(1)) log₂ R(m), where R inverts x ↦ 2^(x log₂ x / 2 − x) on x ≥ 4. The coefficient 1/2 in this upper bound is not known to be optimal.

Theorem 1.2 gives a range of consecutive integers as determinants by changing only (1/2+o(1)) log₂ n rows. Every other row is fixed across the whole interval. Counting shows the leading constant for the number of variable rows is optimal for this interval growth rate.

Theorem 4.1 transfers the first estimate to the minimum number of edges needed to obstruct prescribed color counts, including the equal case. It also gives a two-sided estimate for the inverse of the indecomposable cover problem. The lower bound in that application uses the comparison proved in the appendix.

The results with quantifiers over all large orders depend on the companion inverse construction and Kolpakov’s preprint on packet width. The new grid argument is finite and does not require either of them. This is research developed with AI. It needs independent mathematical review and a current priority check. The arguments share material with the [hypergraph paper](https://github.com/infinityscroll/positive-discrepancy) and the comparison argument for integer relations.

## Reproduce

Use Python 3.10 or later with no third-party modules. Run these commands here.

~~~sh
python3 -B checks/verify.py examples/denominator.json
python3 -B reproduce.py
sh build.sh
~~~

The first command works independently of all construction code. It verifies the order-211 example for 10^60+7, its nonnegative integer weights with a unit, and its determinant. The modulus is the product of distinct primes and exceeds twice the row-norm bound on determinant magnitude. The file contains a zero-based unit index and a numerator vector. Divide this vector by the target to get the inverse row sums. The second command compares the regenerated example and every line of verification.txt. The last command requires pdfLaTeX and standard packages. The bundled PDF of the companion is a fixed input.

To generate another example, run the following commands. The minimum depends on the seed. Lengths 1, 2 and 4 are covered by the tests. The elementary helper for the secondary mass prioritizes simplicity over small finite order.

~~~sh
python3 -B checks/fast.py 2 --describe
python3 -B checks/fast.py 2 1000000000000000000000000000000000000000000000000000000000007 > result.json
python3 -B checks/verify.py result.json
~~~

- [Grid and transpose](checks/grid.py) tests up to 1,024 bits, with exact minor checks through 128 bits and a direct carry identity at every tested size.
- [Fixed rows and adjacent degrees](checks/exercise.py) checks 130 signed interval targets including zero, 219 adjacent pairs and all the gap inequalities for smallest counts 16 through 20,000.
- [Prescribed weights](checks/fast.py) tests 160 elementary lifts and nine constructed from three open paths. It uses a conservative integer upper bound on K to avoid floating point and tries nearest rounding before bounded, seeded random trials. The exact inequalities are verified on every return. A trial limit is an implementation safeguard, not part of the proof.
- [Independent verification](checks/verify.py) has no imports from any other project file. It tests exact equalities and a determinant reconstructed by congruences.

The included Python dependencies reuse the two companion constructions. These checks concern exact finite statements. They do not certify the asymptotic argument or replace a referee report.
