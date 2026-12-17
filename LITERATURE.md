# Literature and independent verification

The question is stability of the first kind for the translationally invariant three-dimensional particle form with two spin-polarized fermions per species. Only unlike pairs interact. Here $\alpha=M/m\ge1$, $a=\alpha/(1+\alpha)$ and $b=1-a$. In papers where the extra particle in a heavy trimer has mass $m$ and the two identical fermions have unit mass, the mass in that paper is $1/\alpha$. In the Moser–Seiringer form the letter $\alpha$ denotes a coupling. The article denotes this form coupling by $\gamma$ and the rescaled coupling by $\nu$.

## What the results establish

| Work | Role and limitations |
|---|---|
| [Finco and Teta, Quadratic forms for the fermionic unitary gas model, Rep. Math. Phys. 69, 131–159 (2012)](https://www.sciencedirect.com/science/article/abs/pii/S0034487712600226) | Background on the charge decomposition for two fermionic species. The article starts with the explicit four-body formula in Moser–Seiringer and proves the parameter-independence identity. The [withdrawn arXiv record 1012.0151](https://arxiv.org/abs/1012.0151) is not used as a theorem. |
| [Correggi, Dell’Antonio, Finco, Michelangeli and Teta (2012)](https://arxiv.org/abs/1201.5740) | Equations (2.16)–(2.18) give the threshold function. For $N=2$, $m>m^*(2)$ gives the stable regime and $m<m^*(2)$ gives collapse. A strict inequality in a coercivity theorem does not decide the endpoint. |
| [Becker, Michelangeli and Ottolini (2018)](https://arxiv.org/abs/1712.10209) | See (2.5) and the discussion of the stable trimer. The onset of a discrete state, the choice of self-adjoint extension and loss of semiboundedness are different issues. |
| [Castin, Mora and Pricoupenko (2010)](https://arxiv.org/abs/1006.4720) | Their four-body effect near 13.384 concerns three identical fermions and one other particle. The antisymmetry and the geometry of contact planes differ in $2+2$. |
| [Endo and Castin (2015, arXiv v3)](https://arxiv.org/abs/1507.05580) | An analytic description of continuous spectral branches and a numerical calculation of the discrete spectrum at zero scaling exponent, up to angular momentum 12. In particular a zero continuum edge persists for all masses in an appropriate parity sector. Figures 3–5 support the conjecture. The present proof works directly in the full quadratic form. |
| [Michelangeli and Pfeiffer (2016)](https://epub.ub.uni-muenchen.de/47397/) | The authors describe a Bethe–Peierls extension and combined analytic and numerical evidence for stability. For this reference the review covers the repository record, [publisher abstract](https://iopscience.iop.org/article/10.1088/1751-8113/49/10/105301) and [Michelangeli’s survey, p. 13](https://people.sissa.it/~alemiche/Michelangeli-ResearchStatement.pdf#page=13). The survey describes the stability finding as numerical. Access was limited to these sources. No quantitative assertion from the full paper is assumed. |
| [Moser and Seiringer, $N+1$](https://arxiv.org/abs/1609.08342) | Their mass criterion is independent of $N$ for one impurity. The disjoint pair exchange in $2+2$ requires a separate estimate. |
| [Moser and Seiringer, $2+2$ (2018)](https://arxiv.org/abs/1801.07925) | Equations (2.4)–(2.9) give the model. Theorem 1 is a sufficient spectral criterion. The numbers near $0.58$ and $1.73$ are a numerical evaluation of a further bound. Equation (3.6) of arXiv v2, numbered (3.7) in the [journal](https://research-explorer.ista.ac.at/download/154/5729#page=5), limits this strategy to a much smaller interval than the conjectured one. |
| [Neko2333OWO (preprint, 18 November 2026)](https://doi.org/10.5281/zenodo.24347779) | Theorems A and B concern a charge inequality at equal masses. Corollary C assumes the identification of the form. Section 1.3 describes the restriction to equal masses. The four-body proof here does not assume this identification or any estimate from that paper. |
| [Goto (preprint, 14 December 2026)](https://arxiv.org/abs/2612.22150) | Proves equal-mass stability for general particle numbers using lattice reflection positivity and a continuum limit. The paper explicitly limits that method to equal masses. It is relevant to the model and does not supply the unequal-mass threshold. |
| [Bo Chen, PC-1130, contribution #792 (December 2026)](https://github.com/OpenRSI-Foundation/physics-commons/issues/792) | A rational certificate covers every sector up to mass ratio $51/5$. A separate analytic argument covers the internal reflection-odd sector throughout the closed trimer window. |

The material reviewed here through 17 December 2026 contains no earlier proof of the sharp unequal-mass $2+2$ criterion for this form. This is a limited literature search. In particular it cannot establish priority.

## Bo Chen's partial solution

The contributor statement on [Physics Commons #792](https://github.com/OpenRSI-Foundation/physics-commons/issues/792) identifies the solver as Bo Chen, GitHub user `bochencs`. The same author submitted [#765](https://github.com/OpenRSI-Foundation/physics-commons/issues/765). We cite the [revision linked by the author](https://github.com/bochencs/pc1130-fermion-stability-102/tree/2aca71dfedc6675e29e6e61564689b256924e703), which supersedes that earlier bound.

* [Proof.md](https://github.com/bochencs/pc1130-fermion-stability-102/blob/2aca71dfedc6675e29e6e61564689b256924e703/Proof.md) gives the all-sector bound for $5/51\le m\le51/5$ and positive shift. The positive margin $3/1000$ is relative to the residual form after the double exchange. A bound by the same multiple of the original diagonal would be stronger.
* [OddSector.md](https://github.com/bochencs/pc1130-fermion-stability-102/blob/2aca71dfedc6675e29e6e61564689b256924e703/OddSector.md) treats the entire closed trimer interval, including its endpoints, for charges that change sign when both centered spectator momenta are reversed in a fixed total-momentum fiber. Together the two results leave the reflection-even sector above $10.2$ through the critical ratio to be controlled.

At that pinned revision we ran `python3 -B -I -S verify_certificate.py`. The published hashes of the verifier and witness file matched. All 13 bands passed with an upper bound of $0.996042405325051$ for the sum of the two Schur bounds. The output matched [the author's record](https://github.com/bochencs/pc1130-fermion-stability-102/blob/2aca71dfedc6675e29e6e61564689b256924e703/proof_verification_output.txt) byte for byte. This rerun checks the rational certificate. The analytic reductions and odd-sector argument are written proofs. Physics Commons [listed the result as AI-checked](https://github.com/OpenRSI-Foundation/physics-commons/issues/792#issuecomment-7689358194). The Lean proof in this repository uses its own estimates and certificates.

## Interpreting the initial domain

[Moser and Seiringer, p. 3](https://arxiv.org/pdf/1801.07925#page=3) use tensor products of Sobolev spaces in and after (2.2) and discuss uniqueness via $H^1(\mathbb R^{12})$. For the regular part these lead to different possible Fourier weights. The [model audit](MODEL_AUDIT.md) gives the definitions and a common core argument. The [formal theorem](formal/Stability/TensorAudit.lean) gives exactly the same lower bounds and closed energy for the single weight and the products over species or individual particles. The charge always starts in the single $H^{1/2}(\mathbb R^9)$ space. For [Correggi et al., p. 6](https://arxiv.org/pdf/1201.5740#page=6) the Lean model uses (2.7)–(2.15) at $N=2$, already in relative coordinates.

## What was recalculated

**Trimer.** With $c=\alpha/(1+\alpha)$ and $r=c/\sqrt{1-c^2}$, the degree-one norm is


$$
 \Lambda(c)=\frac{2(1+r^2)}{\pi r^2}(r-\arctan r).
$$


Integrating the normalized log-radius kernel gives $13.606965697899387$ for the crossing. Direct solution of the formula gives $13.606965697899396$ in binary64 arithmetic. [The Lean proof](formal/Stability/Critical.lean) bounds the root with exact rational polynomial estimates, independently of the floating point computation. [The angular integral proof](formal/Stability/Angular.lean) evaluates the rescaled Legendre degree-one integral and proves its equivalence to this threshold. The code also tests the higher radial multipliers, the sine multiplier and the Gram kernel against independent quadratures. See [known.json](results/known.json).

**Earlier four-body window.** Set $C_m=(1+m)^2/(\pi m^{3/2}(m+2))$, $c_m=2\sqrt{m+2}/[(1+m)\sqrt m]$. In [the published article, Eqs. (5.8)–(5.9)](https://research-explorer.ista.ac.at/download/154/5729#page=11), substitute $x=\kappa^2/(1+c_m\kappa^2)$ and $r=t\sqrt{1+c_m\kappa^2}$. The objective becomes


$$
 2 C_m(1-c_m x)\int_0^\infty\frac{\sqrt{t^2+x}}{(1+t^2)^2}\,dt.
$$


The integral increases strictly and is strictly concave for $x>0$. Its product with the positive decreasing affine factor has negative second derivative on $0<x<1/c_m$. With $u=t/\sqrt{1+t^2}$ the integral is $\int_0^1\sqrt{x+(1-x)u^2}\,du$. For $x<1$ it equals $\tfrac12(1+x\,\operatorname{artanh}\sqrt{1-x}/\sqrt{1-x})$. These identities let [moser.py](cert/moser.py) enclose each unique global maximum by its derivative, using only trial points below 1. They also avoid numerical optimization at a logarithmic endpoint.

- At $m=1$ the calculation gives $\lambda(1)=0.43226247837953310\ldots$ at $\kappa=0.1829631583813084\ldots$. The published discussion reports approximately $0.427$. The discrepancy is immaterial to the proof since both values are below $1/2$. A direct integral calculation agrees with the larger number.
- The sum of the two optimized bounds straddles one at $1.73295274547$ and $1.73295274548$.
- The expression obtained from [journal (3.7)](https://research-explorer.ista.ac.at/download/154/5729#page=5), [arXiv v2 (3.6)](https://arxiv.org/pdf/1801.07925v2#page=5), straddles one at $7.18899205735$ and $7.18899205736$. These signed evaluations are recorded in [moser.txt](results/moser.txt). These are sign brackets for the earlier criteria. Neither is the sharp stability boundary.

**Four-body checks.** [numerics/cartesian.py](numerics/cartesian.py) integrates the expression before the reduction to closed moments, in the original momentum variables, and compares the results at 12 configurations with the formula used to bound the interaction of the exchange terms. See [the data](results/cartesian.json). This tests the derivation in Sections 5–7, including the correlation term. Floating point estimates play no part in the proof of the bound.

## Reproduction

With the optional packages in [requirements.txt](requirements.txt) installed, run

```sh
python3 cert/moser.py
python3 numerics/known.py --check
python3 numerics/cartesian.py --check
```

The first command uses Arb interval arithmetic for the earlier bounds. The next two compare ordinary numerical calculations with the reference files using tolerances. The JSON key `ms_3_6_ceiling` follows the preprint numbering. For the sharp threshold use [the proof checks](VERIFICATION.md).
