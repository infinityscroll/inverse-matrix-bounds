# Large inverse entries for binary and integer matrices

This is a self-contained verification companion to the finite constructions, developed with AI assistance. Lean 4.19.0 checks the two infinite families below using mathlib at c44e0c8ee63ca166450922a373c7409c5d26b00b. The statements are existence theorems for square matrices indexed by ordinary finite ordinals. Neither result assumes the existence of Hadamard matrices at unspecified orders. The growth estimates for all orders, the minor gcd claim and the applications to determinants, thresholds and games are outside this verification.

## Binary matrices

Take any conference matrix of order M, a matrix with zero diagonal, signs elsewhere and Gram matrix (M−1)I. Then there is a binary matrix of order **8M+6** with absolute determinant four and a diagonal entry of its rational inverse equal to

    −((2(M−1))^(4M) − 1)/2.

[Binary.lean](Binary.lean) proves this in **Cyclic.Bin.conference**. It then proves **binary_powers** with M=2^k, using a fully verified recursive construction of skew conference matrices. In particular **binary_262** gives −(62^128 − 1)/2 at order 262. In [RationalEntry.lean](RationalEntry.lean) the predicate Witness n z includes the binary entry condition, absolute integer determinant four and the value −z/2 in the inverse over the rationals.

At n=8M+6 this value has magnitude asymptotic to a positive constant times n^(n/2) 2^(−n) / n³ as M grows. The elementary upper bound at determinant four is n^(n/2) 2^(−n) / 2. These comparisons use ordinary calculus outside Lean.

## Integer matrices

[Theorem.lean](Theorem.lean) uses square integer matrices with ordinary indices 0 through n−1. A Witness n r c means an n by n matrix with every entry in [−r,r], absolute determinant one and some diagonal entry of its inverse equal to c. The inverse is taken over the integers. Absolute determinant one guarantees that it exists there.

* **weighing** takes any square matrix A of order M ≥ 1 with entries −1, 0, 1, zero diagonal and Aᵀ A = D I. For every integer r ≥ 1 it proves a witness at order 4M+1 with c = (4r²D)^(2M) − 1. M is written as m+1 in Lean. The input matrix is indexed by an arbitrary finite type.
* **powers** constructs the required input recursively for every M = 2^k and D = M−1, including the base case. This is an unbounded family with no hypothesis about the existence of a weighing matrix.
* **ternary_257** specializes the second theorem to r=1 and M=64. It proves a ternary matrix exists of order 257, with determinant of magnitude one and inverse entry 252^128 − 1. This is different from the separate order-265 file in the example set.

For orientation, the elementary Hadamard upper bound for a cofactor of order 256 in the last case is 256^128. More generally, when M=2^k the bound divided by c approaches exp(2) as k increases, for every r ≥ 1. The comparison uses ordinary calculus outside these Lean files.

## Guide to the integer proof

1. [Closed.lean](Closed.lean) solves a scalar recurrence in cyclic order. A single adjustable coefficient t makes it possible to prescribe the value at the first index.
2. [System.lean](System.lean) uses a shifted transpose and the Gram hypothesis to reduce simultaneous integer equations to this recurrence. Every right hand side has an integral solution.
3. [Square.lean](Square.lean) gives the explicit matrix. Surjectivity over the integers proves unimodularity. A single right hand side determines the inverse entry.
4. [Radius.lean](Radius.lean) proves the entry bounds when three supports are disjoint, including the border row and column.
5. [Interlace.lean](Interlace.lean) alternates rows and columns from two copies of A. The shifted transpose has the opposite parity pattern. The zero diagonal keeps the diagonal disjoint.
6. [Skew.lean](Skew.lean) constructs skew conference matrices by doubling, starting at order one. It proves the Gram, skew, diagonal and entry conditions.
7. [Theorem.lean](Theorem.lean) reindexes the matrix and states the results above.


## Guide to the binary proof

1. [Pair.lean](Pair.lean) groups two steps of the recurrence in Closed. The identity (D I−R)Q(D I−W)=D²Q is the cancellation needed for the large entry.
2. [Seam.lean](Seam.lean) gives an integer block matrix with one added row and column. It proves surjectivity and solves the special right hand side.
3. [Pivot.lean](Pivot.lean) and [Walsh.lean](Walsh.lean) prove that two changes of basis followed by a bordering operation give determinant magnitude four. An exact integer equation gives four times the inverse entry. Clearing the factor of four avoids a parity assumption.
4. [Extend.lean](Extend.lean) introduces a unit pivot and one variable without changing the determinant or the tracked solution value. [Repair.lean](Repair.lean) uses four such steps to handle the coefficient two and three columns with possible negative signs. [RationalEntry.lean](RationalEntry.lean) changes scalars and reindexes.
5. [Complement.lean](Complement.lean) collects sufficient conditions for all entries of the intermediate matrix to be signs. [Slots.lean](Slots.lean) identifies time slots in two consecutive copies of a cycle. [DoubleSeed.lean](DoubleSeed.lean) supplies the blocks from an arbitrary conference matrix. [Binary.lean](Binary.lean) verifies all support conditions and states the results.

## Concrete matrices and an independent arithmetic check

Both [binary.txt](examples/binary.txt) and [ternary.txt](examples/ternary.txt) are plain text with one row per line. In **one-based** indexing, delete row and column 257 in either file. In the binary example the determinant is +4 and the minor is −2(62^128−1). In the ternary example the determinant is −1 and the minor is −(252^128−1). Dividing the signed minor by the determinant gives the indicated entry.

```sh
python3 -B examples/generate.py
c++ -std=c++17 -O3 -Wall -Wextra -Werror examples/independent.cpp -o verify_examples
./verify_examples
```

The first command regenerates the arrays and compares all bytes. The C++ checker reads the arrays directly and runs modular elimination with trial-division primality checks. Its modulus products exceed 2^1334 and 2^1305, respectively. Both bounds exceed twice the maximum possible magnitude by Hadamard's inequality. The checker requires one sign for each determinant across all primes and checks the relative signs. The arrays and these two programs are outside the Lean proof.

## Fresh replay

With Elan, Git and Python 3 installed, fetch the pinned dependencies and the mathlib cache in a clean directory.

```sh
lake update
lake exe cache get
sh verify.sh
```

Alternatively, point the verifier at an existing directory of the pinned Lake packages with their builds.

```sh
sh verify.sh /path/to/project/.lake/packages
```

The verifier checks the Lean version, verifies each dependency commit against the manifest, and copies only the project Lean sources to a fresh directory. It rebuilds the eighteen local modules in order with warnings as errors. It compares all axiom reports to the included logs. The allowed list is propositional extensionality, classical choice and the quotient axiom. The dependency build cache and Lean toolchain remain trusted. No project object code or proofs by native evaluation are shipped.
