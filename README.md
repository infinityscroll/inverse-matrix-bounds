# Inverse matrices and threshold weights in every dimension

[Main paper, 32 pages](output/pdf/weights.pdf) · [Guide to the proofs](REVIEW.md) · [Formalization](formal/README.md) · [Four generic weighings](four-weighings/README.md)

How much can one entry of the inverse of a binary matrix grow with its order? The paper uses a common construction to control both large entries and large absolute row sums. This yields different estimates for linear threshold gates that test strict inequality and gates that test equality.

For each gate, minimize the largest absolute input coefficient over integral representations, then maximize over all gates of the specified kind on $n$ inputs. The paper gives

$$
w_{\rm strict}(n)=2^{-n}n^{(n+1)/2+o(1)},\qquad
w_{\rm equal}(n)=2^{-n}n^{n/2+o(1)}.
$$

The ratio grows as $n^{1/2+o(1)}$. One [explicit certificate](certificates/gate194.json) forces the coefficient on a designated input to exceed $2.13 \cdot 10^{145}$ in a strict gate on 194 bits. It can be checked with a single command.

~~~sh
python3 -EB checks/check_gate.py certificates/gate194.json
~~~

## What to read

* Sections 2–5 give the order-uniform bounds for inverse entries and absolute row sums. Appendix A derives the polynomial matrix input from the published smooth-summand result of Drappeau and Shao, following Kolpakov.
* Section 6 gives the weight and margin estimates for strict affine threshold gates. A composition theorem gives strict supermultiplicativity whenever the smaller arity is at most nine, except at (1,1). It uses nine explicit signed dual certificates. Three larger examples also have lower-bound certificates.
* Sections 7–8 address positive denominators, primitive circuits, and the weight of exact equality tests as a function of the dimension of the accepted points. The equality tests here are represented linearly. A [separate paper](https://github.com/infinityscroll/exact-threshold-weights) considers higher-degree representations.
* Section 9 gives the regular hypergraph and generic coin-weighing conclusions. Its comparison bound for arbitrary atoms is proved in Appendix B.

## Related results and limits

* The [cyclic construction](cyclic/README.md) gives large inverse entries, explicit determinant intervals and a separate determinant-one construction with a larger error term. The [denominator paper](denominators/README.md) applies this input to exact denominators, fixed rows and color quotas. Read them as companion arguments with shared material.
* The [Lean proofs](formal/README.md) cover two explicit infinite families. The [all-order bounds](output/pdf/weights.pdf) also use analytic estimates. The manuscript identifies the input from [Kolpakov](https://hexagonmath.org/pdf/2612.00445v3) and [Drappeau and Shao](https://arxiv.org/pdf/1602.07885#page=6).
* The strict product inequality for the largest threshold weight holds for sufficiently large total arity. The argument gives no numerical cutoff. It settles all pairs of smaller arity at most nine except for equality at (1,1).
* The [four-weighing calculation](four-weighings/README.md) classifies the two types attaining the known value 30. The [product argument](four-weighings/PRODUCT.md) proves a universal factor of 28. The factor 30 needs an additional hypothesis. See [Alon and Vũ, §4](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf#page=22) for the original questions.

## Reproduce the checks

Use a POSIX shell, a C++17 compiler supporting 128-bit integer intermediates, and Python 3.10 or later. Keep assertions enabled. No Python packages are needed.

    shasum -a 256 -c SHA256SUMS
    python3 -EB checks/check_gate.py certificates/gate*.json
    python3 -EB checks/dual_product.py
    sh verify.sh direct
    sh verify.sh
    sh build.sh

The direct run verifies all four saved matrix examples by modular elimination and the nine composition certificates by integer arithmetic. Section 10 lists all the signed rows, weights and multipliers in the PDF. The nine-input weights and quota come from [Kurz, after Table 6](https://arxiv.org/pdf/1103.1445v2#page=6). The proof uses only the displayed witness and the elementary determinant upper bound. The full run also regenerates those examples and the dense matrices, verifies three gate certificates and the corresponding positive denominators, checks two integer circuits and reproduces the weighing counts up to dimension three. It also tests the small-dimension construction on all 20,884 binary inputs in 96 examples. The build uses pdfLaTeX. PDF bytes can depend on the TeX installation.

Each example matrix consists of rows of space-separated integers. The adjoining metadata gives the order, signed determinant, inverse row and column indexed from one, then numerator and denominator. For the dense certificates the separate metadata instead contains the order, signed determinant, target row, row-sum numerator and denominator, then the integer row. A JSON certificate specifies an actual gate, a designated coordinate, selected cube vertices, signed dual coefficients and a positive denominator. The gate checker verifies the labels and an exact integer linear combination. It does not use the inverse construction.

The papers, software and proofs were developed with AI assistance. They have not undergone external peer review.
