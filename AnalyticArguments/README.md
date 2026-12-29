# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the arguments between the finite checks, the statements that the finite checks establish, and the names of the Lean theorems. |

The text covers the case of 13 points from the beginning to the end.

* Section 1 states the theorem, which is the statement of [Showcase.lean](../Showcase.lean), describes the
  configuration and its three inner products, and gives the structure of the proof.
  Lean files: `HE/Statement`, `N13/Exact`, `N13/Endgame`, `N13/Main`.
* Section 2 proves the lower bound for the energy with a penalty: the kernels around a pair of points, the
  kernels for pairs of pairs, the squares, and the polynomial below $1/(2-2t)$. The kernels for pairs of pairs are
  mean values over Gaussian random variables. Lean files: `HE/FourPointCore`, `HE/FourPointPair`, `HE/WedgeGauss`,
  `HE/WedgeSeries`, `HE/WedgePos`, `HE/FourPointWedge`, `HE/FourPointWedgeSum`, `HE/FourPointTotal`,
  `HE/FourPointTarget`, `N13/Certificate`.
* Section 3 shows why one evaluation of the identity at a point with integer coordinates bounds all its
  coefficients, and how the value at this point is computed with residues. Lean files: `HE/FourPointDigits`,
  `HE/FourPointUnique`, `HE/Ord18/Main`, `HE/FourPointMain`, `HE/FourPointModSound`, `HE/FourPointModMain`,
  `N13/Checks`, `N13/ChecksB`, `N13/Value`, `N13/Bound`.
* Section 4 derives from the penalty that every inner product is close to one of the three values, and that one
  of the points has three neighbours of the same kind. Lean files: `HE/Penalty`, `N13/Data`.
* Section 5 determines the kinds of all pairs of points from four points and their Gram matrix.
  Lean files: `HE/FrameReal`, `HE/FrameSound`, `HE/CloseModel`, `N13/Colours`.
* Section 6 proves the local theorem and completes the proof.
  Lean files: `HE/LocalAlgebra`, `HE/LocalApprox`, `HE/Orbit`, `HE/FormCheck`, `HE/Final`, `N13/Exact`, `N13/Near`,
  `N13/Data`, `N13/Endgame`.
* Section 7 compares the proof with the original proof of Lukas Liehr, and contains the references.

The files `HE/…` are in the folder [LeanCode](../LeanCode/README.md), the files `N13/…` in the folder
[Certificates](../Certificates/README.md).
To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
