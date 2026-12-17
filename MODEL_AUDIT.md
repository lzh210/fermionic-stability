# Identifying the physical problem in the theorem

## Which question is answered?

Take the four-body form in [Moser and Seiringer, *Math. Phys. Anal. Geom.* 21, 19 (2018), pp. 3–4](https://research-explorer.ista.ac.at/download/154/5729#page=3) (MS). The two species contain two identical fermions each. There are four unlike contacts with one real form parameter. Work in $\mathbb R^3$ with no trap, keeping the center of mass. The question is whether the energy is bounded below on the unit sphere. This is the question posed immediately before Section 2 of MS. It is sometimes called stability of the first kind.

The answer for their masses $1/2,1/2,m/2,m/2$ is

$$
 \max(m,1/m)\le\alpha_*,\qquad
 13.6069656978993<\alpha_*<13.6069656978995.
$$

The proof also compares with the *relative* three-body form of [Correggi, Dell'Antonio, Finco, Michelangeli and Teta, Eqs. (2.7)–(2.18)](https://arxiv.org/pdf/1201.5740v1#page=6) (CDFMT) at $N=2$. Either species can be the identical pair. Their three-body mass parameter is the mass of the different particle divided by that of an identical one.

The result concerns the specified initial forms and, where bounded below, their form closures. In particular it supplies a self-adjoint realization at each endpoint. It does not classify other extensions, identify a limit of finite-range potentials, or infer a stability threshold from numerical absence of a four-body Efimov effect. The bare delta symbol in [MS (1.1)](https://research-explorer.ista.ac.at/download/154/5729#page=2) is a motivation for the model. The mathematically operative definition is (2.1)–(2.9). Throughout this audit $\gamma$ denotes the real **form** coupling $\alpha$ of MS (2.4). No identification with the symbol multiplying the formal delta in (1.1) enters the theorem.

## Boundary of the formal check

The joint theorem [`Stability.audited_source_model`](formal/Stability/TensorAudit.lean) has no hypotheses. Its type is

```lean
(((Contact.WellDefined ∧ Contact.Threshold) ∧ Contact.ClosureAtThreshold) ∧
    Contact.FourierEquivalence) ∧ Contact.TensorEquivalence
```

The five predicates live in separate problem files. These can be compiled without any module of the proof. [Verification instructions](VERIFY-MODEL.md) describe the order of construction. [Nanoda's rendering](results/lean-statement-model.txt) allows comparison with the elaborated constants. [The transitive dependency report](results/lean-model-dependencies.txt) checks that the theorem uses the relevant comparison lemmas as well as the critical bounds. Reading the papers and deciding which model they specify is a mathematical review task. The bridge from the five Lean statements to the result is machine checked.

A separate [transcription](formal/JournalProblem.lean) imports three modules of Mathlib and no local definition. It defines the regular space by two closures of spans of simple tensors. It builds the potential from two finite sums over the particle labels, selecting the spectator by complementing each label. The [comparison](formal/JournalAudit.lean) first identifies the Fourier conventions (`fourier_iff`), derives the product weight on the antisymmetric sector (`regular_iff`) and expands the sum (`potential_eq`). Then `four_eq` and `three_eq` prove equality of the entire energy graphs at the same parameters. No stability hypothesis enters either identification. In particular the lower bound and collapse concern the same energies. The statement `Journal.Finite` quantifies over all admissible decompositions before requiring the energy to have any value.

For a line-by-line comparison the source versions used here have these SHA-256 digests.

| Source | Digest |
|---|---|
| [MS journal PDF](https://research-explorer.ista.ac.at/download/154/5729) | `fa71881210e0742e3dde36ad7ec7805b8ee80f1514991dc7179011ce3554c652` |
| [MS arXiv v2](https://arxiv.org/pdf/1801.07925v2) | `cf8a770c83d40acf3dde6b5bfaf074b188f78e3b449954fc8b22a5e9b1f81275` |
| [CDFMT arXiv v1](https://arxiv.org/pdf/1201.5740v1) | `c43985b2232c14ab8f88b35740d6629a2ddb2540f1ad1ce479ceadd2b3340a59` |

A PDF can be regenerated upstream with different metadata. The equation numbers and version identifiers are the primary references.

## Four particles

The relevant definitions are in [PhysicalModel.lean](formal/Stability/PhysicalModel.lean). All variables appearing in a squared momentum are three-vectors, with $p^2=|p|^2$. Lebesgue measure is used in every block. A product of Euclidean spaces in Lean may carry a maximum norm. The formula uses the **sum of the squared block norms** everywhere the Euclidean square is required. The product measures are exactly the Euclidean volume measures in the chosen coordinates, as checked by `split_axes_volume` in [FourierChart.lean](formal/Stability/FourierChart.lean).

| Read in MS | Read in `Contact` | Check |
|---|---|---|
| (1.1), (2.1) | `V`, `X`, `free4` | $X=((p_1,p_2),(k_1,k_2))$, $h_0=p_1^2+p_2^2+(k_1^2+k_2^2)/m$. The two inverse kinetic coefficients are $1$ and $1/m$ in units with $\hbar=1$. |
| (2.2) and text after (2.3) | `fermion4`, `inputs4`, `weight` | Independent changes of sign under $p_1\leftrightarrow p_2$ and $k_1\leftrightarrow k_2$. The charge has **no** exchange constraint, with one spectator of each species. Its squared norm is weighted by $\sqrt{1+P^2+p^2+k^2}$. |
| (2.3) | `c11`, `c12`, `c21`, `c22`, `split4` | Set $\xi_{ij}=\xi(p_i+k_j,p_{3-i},k_{3-j})$. The numerator is $+\xi_{11}-\xi_{12}-\xi_{21}+\xi_{22}$. Every term has denominator $h_0+\rho$ with $\rho>0$. |
| (2.4)–(2.5) | `kinetic4`, `energy4`, `form4` | The positive regular integral uses $h_0+\rho$. The subtraction is $-\rho\lVert \psi\rVert _2^2$ on the **whole wave**. There is a factor $4$ on both the charge energy and $\gamma\lVert \xi\rVert _2^2$. |
| (2.6) | `diagonal4`, `charge4` | $2\pi^2(m/(m+1))^{3/2}\int \lvert \xi\rvert ^2\sqrt{P^2/(1+m)+p^2+k^2/m+\rho}$. The exponent is a real power. |
| (2.7), (2.8), (2.9) | `exchange4`, `charge4` | Left factor $\overline{\xi_{11}}$ in each. The right factors are $+\xi_{21},+\xi_{12},-\xi_{22}$, respectively. There is no $2\pi$ factor on these three integrals. |

Here $\rho$ is the shift called $\mu$ in MS. The horizontal sign pattern in the potential and that in the energy have different roles. The latter subtracts the disjoint exchange. For example (2.7) keeps the $k_2$ spectator and has total momentum $p_2+k_1$ on the right. This distinguishes it from the other single exchange even for unequal masses.

### Genuine $L^2$ vectors and ordinary integrals

`L D` is `Lp ℂ 2` with its Hilbert norm, so that unit normalization is tested on the particle wave. The graph `form4 w m ρ γ ψ e` quantifies the regular part and the charge, requires the split almost everywhere and requires equality of the **complex** energy to the real number $e$. There are three issues with interpreting this graph.

1. Evaluating an $L^2$ representative on a lower-dimensional set can be ambiguous. Here the map onto the three charge variables is a projection after an invertible linear change of coordinates. For the first contact use $P=p_1+k_1,\ q=p_1-aP,\ a=1/(1+m)$, with the spectators unchanged. The Jacobian has absolute determinant one. A null set pulls back to a null set by the product measure theorem, also with an infinite last factor. Swaps give the other contacts. The same argument applies to the trimer projections. The equivalences `contact_four_iff` and `contact_three_iff` quantify over arbitrary representatives, see [ModelGraphFour](formal/Stability/ModelGraphFour.lean) and [ModelGraphThree](formal/Stability/ModelGraphThree.lean).
2. Lean assigns a default value to the Bochner integral of a nonintegrable function. [PhysicalAudit](formal/Stability/PhysicalAudit.lean) makes integrability of the individual terms a conclusion for every admissible input. Conjugating and swapping the relevant labels gives each exchange integral back. The imaginary part vanishes **before** taking their sum. The equivalence to the working real form uses `ms_integrable` and `ms_real` in [MSEquality](formal/Stability/MSEquality.lean).
3. A lower bound on an empty graph would be vacuous. `properForm` asserts density in precisely the antisymmetric sector, an attained unit norm, uniqueness of the energy, complex homogeneity and the parallelogram law on a linear domain. `validity4` also guarantees existence and uniqueness of the wave for each input and uniqueness of both summands for a given wave. `validity3` uses the CDFMT prescription with the wave as input and a uniquely determined charge. See [ModelDomainFour](formal/Stability/ModelDomainFour.lean) and [ModelWellDefined](formal/Stability/ModelWellDefined.lean).

In particular `stable` is boundedness below of real energy values on the actual unit sphere. It agrees with the homogeneous lower bound predicate for these graphs by rescaling any nonzero wave. The zero vector has energy zero by homogeneity and single-valuedness. Outside the stability window `collapse` explicitly supplies a unit wave below every real target. This excludes every semibounded form that agrees with all initial energies.

### Fourier convention and Sobolev products

[PositionSpec](formal/Stability/PositionSpec.lean) uses

$$
 (U_d f)(p)=(2\pi)^{-d/2}\int e^{-i x\cdot p} f(x)\,dx
$$

on $L^1\cap L^2$, as in [CDFMT, p. 4](https://arxiv.org/pdf/1201.5740v1#page=4). This is the unitary momentum convention used to read MS, where transforming the regular part in (2.5) carries no extra Parseval factor. The expression in Lean is the positive square root of $((2\pi)^{-1})^d$. Existence and uniqueness of a surjective complex linear isometry agreeing with that formula are proved in dimensions 3, 6, 9, and 12. This includes the rescaling from the frequency convention in Mathlib. With wave, regular part and charge in position space, the graph uses the physical wave and charge norms, and the Fourier formulas of the papers for the singular part and integrals. [PositionAudit](formal/Stability/PositionAudit.lean) proves that these graphs correspond for **every** such pair of transforms, with preservation of both symmetries, all lower bounds, normalized collapse and completed energies. This is a statement about the source prescription in position and momentum coordinates. No pointwise trace of a general $L^2$ vector is used.

For Sobolev spaces use the Bessel potential definition. Write $P_0=p_1^2+p_2^2$, $K_0=k_1^2+k_2^2$. The notation and prose near MS (2.2) refer to a tensor product between species, a tensor product within a species, and $H^1(\mathbb R^{12})$. We check all three readings. The weights multiply the **squared** absolute value.

| `Regularity` | Regular space in the antisymmetric sector | Weight |
|---|---|---|
| `isotropic` | $H^1(\mathbb R^{12})$ | $W_1=1+P_0+K_0$ |
| `species` | Hilbert tensor product of two antisymmetric $H^1(\mathbb R^6)$ spaces | $W_2=(1+P_0)(1+K_0)$ |
| `particles` | Hilbert products of $H^1(\mathbb R^3)$ within each species, then the product of the two antisymmetric sectors | $W_4=\prod_i(1+p_i^2)(1+k_i^2)$ |

The third line implements the literal nested tensor notation. The first is the natural kinetic-energy space. [TensorSpec](formal/Stability/TensorSpec.lean) characterizes these Hilbert products without assuming an identification of abstract completions. The coordinate $J_w f=\sqrt w\,U f$ is linear, isometric for the weighted norm and onto ordinary $L^2$, including the appropriate sector. For position tensors $f\otimes g$ the coordinate with product weight is $J_w f\otimes J_w g$. The inner product on simple tensors factors. The span of these vectors is dense in the indicated closed sector. These are precisely the defining properties of the Hilbert tensor product, since the map on the algebraic span preserves its Gram matrix and has dense image in a complete space. See [TensorAudit](formal/Stability/TensorAudit.lean), [TensorTotal](formal/Stability/TensorTotal.lean) and [TensorAnti](formal/Stability/TensorAnti.lean).

The three weights can give different initial domains. They satisfy $W_1\le W_2\le W_4$. For any fixed shift, cut off the regular Fourier part by $\mathbf1_{W_1<n}$ and keep the charge unchanged. The cutoff commutes with both swaps. The regular kinetic energy of the tail tends to zero and the waves converge in $L^2$. Hence all lower bounds agree and, on the stable interval, the initial domains are cores for the same closed form. Even if one starts with finite sums of simple tensors for the regular part, the density just described and $W_1\le W_i$ give the same approximation in the kinetic norm. The last finite-span observation is a consequence of the tensor statement. The graph theorem itself quantifies the three displayed weights.

For the single weight and for the relative trimer, `WellDefined` includes equality of the initial graphs across positive shifts. For the two product weights it gives equality of **all lower bounds**. `ClosureAtThreshold` gives equality of the **closures** in the stable case across weights and shifts. No equality of the stronger initial domains across shifts is required.

### Dimensionless coefficients and energy units

Let $a=1/(1+m)$, $b=m/(1+m)$. Thus $a+b=1$ and $a/b=1/m$, the mass of the first species divided by that of the second. Use $E=b h_0$, $\mu=b\rho$, $u=b\xi$, $\nu=\gamma/(2\pi^2 b)$. No momentum coordinates are rescaled in this step. With $D_{\rm MS}$ the square root in (2.6) and $D$ the working diagonal,

$$
 D^2=abP^2+bp^2+ak^2+\mu=bD_{\rm MS}^2,\qquad
 G_\mu u=\frac{b(\xi_{11}-\xi_{12}-\xi_{21}+\xi_{22})}{b(h_0+\rho)}
         =G_\rho^{\rm MS}\xi.
$$

On the **same argument** $\xi$ the relation between charge energies is

$$
 T^{\rm MS}_\rho[\xi]=2\pi^2 b\,\mathcal T_{a,\mu}[\xi].
$$

Indeed the normalized diagonal picks up $\sqrt b$ and the normalized exchanges have coefficient $1/(2\pi^2 b)$ relative to the MS integrals. In the **wave** identity the working charge is $u=b\xi$, so

$$
 \begin{aligned}
 \mathcal F_\nu[\psi]
 &=\int (E+\mu)|\varphi|^2-\mu\|\psi\|^2+
    8\pi^2\{\mathcal T_{a,\mu}[b\xi]+\nu b^2\|\xi\|^2\}\\
 &=b F_\gamma^{\rm MS}[\psi].
 \end{aligned}
$$

This is an invertible correspondence of data for the kinetic space. The form bound $-2500(\max(0,-\nu))^2$ becomes $-625(\max(0,-\gamma))^2/(\pi^4 b^3)$ on the MS unit sphere. The result is homogeneous of degree two in the attractive coupling. A concrete check at $m=1$ gives $a=b=1/2,\ \mu=\rho/2,\ u=\xi/2,\ \nu=\gamma/\pi^2$ and lower bound $-5000(\max(0,-\gamma))^2/\pi^4$.

The formal comparison uses `contact_power`, `contact_exchanges` and `contact_energy_four` in [ModelFour](formal/Stability/ModelFour.lean), `ms_T_scale` and `ms_form_scale` in [MSEquality](formal/Stability/MSEquality.lean), `ms_domain_iff` in [MSDomain](formal/Stability/MSDomain.lean) and `contact_lower_four` in [ModelGraphFour](formal/Stability/ModelGraphFour.lean). This last equivalence includes the passage from normalized Hilbert-space vectors to function representatives as well as the regular core argument.

## Three particles

In [CDFMT (2.2)–(2.5)](https://arxiv.org/pdf/1201.5740v1#page=5), the coordinates are $y_i=x_0-x_i$ and $X=(mx_0+x_1+x_2)/(m+2)$. Expanding the kinetic energy gives

$$
 -\frac{\Delta_X}{2(m+2)}
 +\frac{m+1}{2m}\left(-\Delta_{y_1}-\Delta_{y_2}
                    -\frac{2}{m+1}\nabla_{y_1}\!\cdot\nabla_{y_2}\right).
$$

In each spatial component the coordinate map has determinant one. The inverse is $x_0=X+(y_1+y_2)/(m+2),\ x_i=x_0-y_i$. The relative energy in the paper is in the units inside the parentheses. This explains the sign and size of the mixed Fourier term. The formal comparison starts at the specified relative model. It does not have to postulate that the four-body charge separates into copies of the three-body problem.

| CDFMT at $N=2$ | Read in [PhysicalModel](formal/Stability/PhysicalModel.lean) | Specialization |
|---|---|---|
| (2.7)–(2.8) | `free3`, `diagonal3` | $h(p,t)=p^2+t^2+2a\,p\cdot t$, $G_\lambda=(h+\lambda)^{-1}$, $L_\lambda(p)=2\pi^2\sqrt{(1-a^2)p^2+\lambda}$. The sum over pairs of charge arguments is empty. |
| (2.9)–(2.10), (2.12) | `fermion3`, `regular3`, `inputs3` | $\phi=\psi-(v(t)-v(p))/(h+\lambda)$. The wave is odd under the swap and the potential is odd, so the regular part is odd too. Its weight is $1+p^2+t^2$. The initial charge space is $H^{1/2}(\mathbb R^3)$ by (2.12). The larger $H^{-1/2}$ used to introduce the potential before (2.9) is unnecessary here. |
| (2.11) | `energy3` | $\int h\lvert \phi\rvert ^2+\lambda\lVert \phi\rVert ^2-\lambda\lVert \psi\rVert ^2+2\Phi$. On $H^1$ the free term has its quadratic form meaning. |
| (2.13)–(2.15) | `diagonal3`, `exchange3` | $\Phi=\int(\eta+L_\lambda)\lvert v\rvert ^2+\int\overline{v(p)}v(t)/(h+\lambda)$. The off-diagonal sign is positive and $N-1=1$. The scalar $\eta$ denotes the paper's coupling. |
| (2.16)–(2.18) | `trimerScore`, `critical` | $\Lambda(m,2)=\frac2\pi(m+1)^2\bigl(1/\sqrt{m(m+2)}-\arcsin(1/(m+1))\bigr)$. The positive ratio $\alpha_*$ solves $\Lambda(1/\alpha_*,2)=1$. |

The identities $1-a^2=m(m+2)/(m+1)^2$ and $a/\sqrt{1-a^2}=1/\sqrt{m(m+2)}$ give the exact threshold function in normalized coordinates. The trimer's working coupling is $\eta/(2\pi^2)$ and its **particle energy is unchanged**. See [CDFForm](formal/Stability/CDFForm.lean), [CDFComparison](formal/Stability/CDFComparison.lean), [ModelGraphThree](formal/Stability/ModelGraphThree.lean) and `source_score` in [ModelThreshold](formal/Stability/ModelThreshold.lean).

The first trimer becomes unstable for $m<1/\alpha_*$. For the second, exchange the roles of the species, giving $1/m<1/\alpha_*$, i.e. $m>\alpha_*$. In particular when $m\le1$, testing the trimer with the first species repeated suffices. `Threshold` independently quantifies three positive shifts and three real couplings. This comparison is about stability for every such choice. No equality of energy spectra between particle numbers or matching of coupling units across different forms is needed.

## Completion and the meaning of a Hamiltonian

[PhysicalClosure](formal/Stability/PhysicalClosure.lean) uses the real-valued energy graph $F$, including its negative part. Suppose $F[x]\ge B\|x\|^2$. The norm squared $q[x]=F[x]+(1+|B|)\|x\|^2$ dominates $\|x\|^2$. For an $L^2$-Cauchy sequence,

$$
 q[u_n-u_j]\longrightarrow0
 \ \Longleftrightarrow\ |F[u_n-u_j]|\longrightarrow0.
$$

This is the reason the unshifted `differences` predicate is used together with a Hilbert-space Cauchy or convergence assumption. Conversely the $q$-Cauchy property already forces the $L^2$ property. The same observation at limit zero identifies `closable` with the usual sequential criterion. For such a sequence, $q[u_n]$ converges by the triangle inequality in the shifted form norm, and so does $F[u_n]$. The explicit energy limit in `completed` therefore retains the whole closure. This graph does not introduce an assumed parametrization of new charges.

`closureLaw` gives inclusion, density, single-valuedness, completeness including convergence of the energies of differences to the limit, idempotence, and preservation of every scalar lower bound. See [ModelCauchy](formal/Stability/ModelCauchy.lean), [ModelLimit](formal/Stability/ModelLimit.lean), [ModelComplete](formal/Stability/ModelComplete.lean) and [ModelClosure](formal/Stability/ModelClosure.lean).

On the complete antisymmetric subspace $S$, with inner product conjugate-linear in its first slot, `associated` requires $x$ to be in the completed form domain and

$$
 \overline F[x+v]=\overline F[x]+\overline F[v]+2\operatorname{Re}\langle y,v\rangle
 \quad\text{for every completed form vector }v.
$$

Here the bar denotes closure. Polarize the positive shifted form and subtract the shift. Testing both $v$ and $iv$ gives $\overline F(x,v)=\langle y,v\rangle$. Conversely that equation implies the displayed relation. The tests through the whole domain are essential. In particular a formula for expectations on an unspecified operator domain would not determine the associated operator. [ModelOperator](formal/Stability/ModelOperator.lean) supplies the full graph, self-adjointness, closedness, density of its operator domain and equivalence of all energy lower bounds. Uniqueness refers to this graph in the given antisymmetric Hilbert space. Equality of completed four-body energies across shifts and weights thus fixes the same operator.

The position graph has the same completed energies under its unitary identification. Conjugation of the variational relation by that unitary gives the corresponding operator in position space. The Lean statements separately give the operator on the momentum sector and the unitary equivalence of the form graphs. The last conjugation is an immediate mathematical consequence.

## Checks that matter most in review

* Change one factor $b$ in the transformation of the charge and either the split or the coupling identity fails. The proof checks both separately.
* Testing real-valued trial charges would risk missing complex antisymmetric waves. The quantified states and charges are complex. Each original integral is proved convergent and real.
* The scalar $13.606965$ is descriptive. All endpoint inequalities use the exact root. Its rational enclosure alone would leave an undecided interval.
* A homogeneous nonnegativity estimate suffices at zero form coupling. For finite attractive coupling a positive-shift estimate in the unweighted charge norm is necessary for the argument used here. The proof supplies it also at criticality.
* Outside the interval the trials can have zero regular part at the prescribed shift, as shown by [PureCollapse](formal/Stability/PureCollapse.lean) and `contact_collapse_four`. Strengthening only the regular space does not remove the instability.
