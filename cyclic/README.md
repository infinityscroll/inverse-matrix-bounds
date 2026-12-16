# Anti-Hadamard matrices and intervals of binary determinants

[Companion to the main paper](../README.md) · 16 December 2026. The manuscript, code and checks were developed with AI assistance.

[Paper](output/cyclic.pdf) · [LaTeX](main.tex) · [Exact test results](verification.txt) · [Standalone checker](checks/verify.cpp)

## What to verify

Theorem 2.1 is the main construction. Given a square matrix polynomial with sign coefficients and constant Gram matrix, it produces the following three objects. In the notation of the paper, h = 4d(a+1), D = da and Z = D^(h/2) − 1.

* A binary matrix of h rows and h+1 columns has a first row of ones and maximal minors of gcd one. One minor has magnitude 2Z. This gives the interval of binary determinants via the short extra rows in Section 4.
* A binary square of order h+6 has absolute determinant 4 and inverse entry of magnitude Z/2.
* Over the integers between −r and r, the order is h+1, absolute determinant one and inverse entry of magnitude (4r²D)^(h/2) − 1.

Theorem 5.1 attains the same all-order asymptotic estimate for **binary matrices of determinant magnitude one**. Starting at width e, put d=4e and use the same convention for h and D at this larger width. The cost is O(d log(2d)) additional rows. The proof joins the disjoint cycles into a single open path by conjugating the shift using a second evaluation of the input polynomial. The result also covers signs with minimum nonzero determinant magnitude. The spacing of the available orders depends on [Kolpakov, Lemma 5 and equation (2)](https://hexagonmath.org/pdf/2612.00445v3). The finite assertions above can be evaluated for any supplied input satisfying the polynomial identity. The test program uses elementary Golay pairs and small recursive packets, including odd lengths. It does not evaluate the asymptotic constant in the preprint or verify its number theory. The logarithmic loss in Theorem 3.3 is O(Γ(n) log n) for the binary and sign cases. Γ grows more slowly than every fixed iterated logarithm but it is unbounded. No fixed polynomial factor at every order is asserted.

## Independently readable examples

All file entries are decimal integers separated by spaces, one row per line and no header. Deletion indices start at 1. In the last column of the table, the determinant is that of the submatrix remaining after the indicated row and column have been removed, before the cofactor sign.

| File | Order | Determinant | Delete row, column | Minor determinant |
| --- | ---: | ---: | --- | ---: |
| [Binary](examples/binary.txt) | 270 | 4 | 266, 265 | −2(2^792 − 1) |
| [Ternary](examples/ternary.txt) | 265 | 1 | 265, 265 | −(2^1056 − 1) |
| [Prescribed](examples/prescribed.txt) | 109 | 123456789012345678901234567890 | 109, 89 | −2(20^44 − 1) |
| [Unimodular binary](examples/open.txt) | 248 | 1 | 2, 59 | Negative of the [120-digit inverse entry](examples/open-entry.txt) |

The first two rows use a=32 and d=2. The third uses a=10 and d=2. For the third case, determinants of either sign through the magnitude of the displayed minor are achieved by varying only 20 rows of the same matrix. The Python checks test endpoints and selected interior values. For the order-29 family they test every target from −510 to 510. The order-248 example in the fourth row uses a=4, e=2, d=8. Its metadata line gives the order, the row and column of the inverse entry, then its value. The minor swaps those indices.

## Reproduction

Run from the root of this directory. Python 3.10 or later, its standard library and a C++17 compiler suffice.

```sh
python3 -B reproduce.py
```

The script compares the freshly computed results with [verification.txt](verification.txt). The independent compiled checker uses 19, 47, 46 and 43 distinct primes in its four tests. In each case the product exceeds twice the bound on the determinant and the minor, so the integer checks are exact. To check only those files, use

```sh
c++ -O3 -std=c++17 checks/verify.cpp -o /tmp/verify-cyclic
/tmp/verify-cyclic
```

To run just the Python portion or print a binary matrix with a specified determinant in JSON, use

```sh
python3 -B reproduce.py --python-only
python3 -B checks/prescribe.py 10
python3 -B checks/prescribe.py 10 123456789012345678901234567890 > matrix.json
```

The positional arguments are sequence length and target determinant. Omitting the target prints the order and certified radius. The generator accepts powers of two and ten times a power of two. Supply a power of two at least two with the optional --width flag. Full matrices take quadratic storage. The worked examples use widths 2 through 16.

To rebuild the typeset manuscript run `sh build.sh` with pdfLaTeX, Latin Modern and the packages listed in [main.tex](main.tex). The build uses three passes and halts on unresolved warnings or overfull boxes.

## Which parts the code checks

* [chain.py](checks/chain.py) constructs the sign matrix without multiplying large dense blocks, checks the polynomial correlations and computes signed maximal minors by a fraction-free solve. It checks the exact cofactor difference 2F and recomputes the determinant and a minor of the square border. Removing the change in the column at time zero gives a negative control with gcd 5592405 in place of one.
* [box.py](checks/box.py) constructs the integer version separately, tests the unit determinant and its large minor, and checks the gcd. No skew matrices occur in this construction.
* [packets.py](checks/packets.py) implements both operations of Lemma 4 of Kolpakov. It verifies a sample of packets before and after the Walsh step, then uses lengths three and five in the matrix tests.
* [prescribe.py](checks/prescribe.py) uses the elementary variant of the rounding argument obtained by taking a unit coordinate in place of an orthogonal projection. If c is the cofactor vector, p is an integer solution of p·c=1 and j is its last index, write p=eⱼ/cⱼ + Bᵀu. Multiply by the target and round the coefficients of the rows. This works through |cⱼ| and needs a single linear solve for all targets. The proof in the text works through the largest |cᵢ|.
* [path.py](checks/path.py) verifies all twelve sign choices across six inputs for Section 5. The tests check both Gram identities, the shift conjugation, the rank correction, a solution with a large entry and all binary pivot eliminations. Each reduced determinant is checked by fraction-free elimination. Four expanded determinants are checked again directly, and one further case by the independent C++ code.
* [saturate.py](checks/saturate.py) checks an earlier alternative with O(log h / log log h + log d) extra rows. It verifies the two replacement columns in the conversion from determinant four to determinant one. The reduced system was tested on 13 inputs and the full binary expansion on four. The 11 signed scalar multipliers were also checked directly. For this earlier method the extra rows are costly in these small examples.
* [export.py](checks/export.py) regenerates the first three text examples in memory and verifies exact byte equality. Its --write flag writes them to disk.
* [verify.cpp](checks/verify.cpp) reads only the four example matrices. It does not call the generator. It checks the alphabet, shape, determinant and indicated minor by modular elimination, requiring a consistent sign over all primes.

These checks concern specified finite calculations.
