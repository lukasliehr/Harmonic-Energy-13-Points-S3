# Certificates

The Lean modules of the proof for 13 points, with the data of its certificates: 101 modules
with 39.5 MB of source. They form the Lake library `N13`; the module `N13.Main` is the file
`N13/Main.lean`. The definitions, the checkers and the general theorems are in the folder
[LeanCode](../LeanCode).

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Certificate](N13/Certificate.lean) | The certificate of the four-point bound: matrices of integers, stored by columns, each column as one or a few natural numbers. | |
| [Base](N13/Base.lean) | The moduli $2^K-1$, and simple properties of the kernels for pairs of pairs. | `HE.FP.N13.weds_ok` |
| `Pp00` to `Pp21` | The values of the kernels around a pair. | |
| `Sp00` to `Sp12`, `Dp00` to `Dp06` | The values of the squares, and of the squares multiplied by the Gram determinant. | |
| [W3](N13/W3.lean), `W00` to `W16a` | The kernels for pairs of pairs at four points: the value, and its residues modulo the 83 numbers $2^K-1$. | |
| [F3](N13/F3.lean), `F00` to `F04`, `Y00` to `Y03` | The kernels for pairs of pairs that share a point. Their sum is a polynomial in three variables: its value at one point modulo 44 of these numbers, its coefficients, and its values at the images of the point. | |
| [ChecksW](N13/ChecksW.lean), [ChecksF](N13/ChecksF.lean), [ChecksL](N13/ChecksL.lean) | The product of the moduli is large enough to give the exact values; the value and the size of the polynomial in three variables. | `HE.FP.N13.w3_small`, `HE.FP.N13.f3_small` |
| [ChecksV](N13/ChecksV.lean), `ChecksV1`, `ChecksV2`, [ChecksS](N13/ChecksS.lean), [ChecksB](N13/ChecksB.lean) | Bounds for the coefficients and the degrees of the parts, and of the whole identity. | `HE.FP.N13.bound_ok` |
| [Checks](N13/Checks.lean) | The digits of the value of the identity. | `HE.FP.N13.digits_ok` |
| [Value](N13/Value.lean) | The value of the identity at one point from its parts, and the bound for all its coefficients. | `HE.FP.N13.small` |
| [Bound](N13/Bound.lean) | The lower bound for the energy with the penalty. | `HE.FP.N13.penaltyBound` |
| [Exact](N13/Exact.lean), [Near](N13/Near.lean) | Exact facts about the best configuration, and approximations of the cosines and sines of $2\pi k/13$. | `HE.gram13`, `HE.near13` |
| [Data](N13/Data.lean) | The penalty and its tolerances, and the quadratic form of the local theorem. | `HE.psd13_ok` |
| [Colours](N13/Colours.lean) | The patterns of the colours of four points, with their certificates. | |
| [Endgame](N13/Endgame.lean) | The theorem from the lower bound. | `HE.harmonic13_of` |
| [Main](N13/Main.lean) | The theorem in the form of the library. | `HE.harmonic13` |

The modules with a number in their name are parts of one computation. They are separate so that
no process needs much memory and several of them can be compiled at the same time.

The showcase file [Showcase_WithProofs.lean](../Showcase_WithProofs.lean) imports `N13.Main` and
`HE.Euclidean` and translates `HE.harmonic13` into the language of Euclidean space.

## The computer-assisted proof

Lukas Liehr solved the problem for 13 points with a computer-assisted proof in the repository
[HarmonicEnergy](https://github.com/lukasliehr/HarmonicEnergy). The formalization follows the plan
of that proof, with new certificates. Section 7 of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf) compares
the two proofs.
