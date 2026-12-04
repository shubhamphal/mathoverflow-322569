# Pimsner-Popa Bases in Higher Relative Commutants of Finite-Index Subfactors (MathOverflow 322569)

Complete, self-contained Lean 4 (`leanprover/lean4:v4.35.0-rc2`, Mathlib
`v4.35.0-rc2`) formalization resolving both the main question (in the negative)
and the finite-depth bonus question (in the affirmative, with sharp extremal
bounds) of [MathOverflow question 322569](https://mathoverflow.net/questions/322569)
(*"Pimsner-Popa basis dealing with higher relative commutants"*, posed by
Sebastien Palcoux on February 6, 2019; last edited February 12, 2021),
accompanied by a concise AMS LaTeX paper in
[`paper/mathoverflow_322569.tex`](paper/mathoverflow_322569.tex) (compiled to
[`paper/mathoverflow_322569.pdf`](paper/mathoverflow_322569.pdf)).

## Mathematical summary

Let $N \subseteq M = M_0$ be a finite-index unital inclusion of type
$\mathrm{II}_1$ factors of Jones index $\lambda = [M_0 : N] \ge 1$, with
Markov Jones tower $N \subseteq M_0 \subseteq M_1 \subseteq M_2 \subseteq
\cdots$ (Jones projections $e_k \in M_{k + 1}$, $\mathrm{tr}(x e_k) =
\lambda^{-1} \mathrm{tr}(x)$ for $x \in M_k$), downward tunnel
$N_{-1} \subseteq N \subseteq M_0$ (projection $e_{\mathrm{sub}} \in
M_0$), and canonical dual commutant basic construction $M_0' \subseteq N'
\subseteq C'$ (dual projection $e_{\mathrm{dual}} \in C'$ and canonical
Pimsner-Popa expectation $E_{M_0'}(y) = \lambda^{-1} \sum_i \lambda_i^*
y \lambda_i$). A finite family $\{ \mu_j \} \subset N'$ is a right
Pimsner-Popa basis for $(M_0' \subseteq N', e_{\mathrm{dual}})$ if
$\sum_j \mu_j^* e_{\mathrm{dual}} \mu_j = 1$.

1. **Negative resolution of the main question
   (`exists_irreducible_index_four_counterexample`,
   `not_mathoverflow_322569`).** Using an infinite-depth dihedral $D_\infty$
   construction over the free-group $\mathrm{II}_1$ factor core, we build an
   irreducible ($N' \cap M_0 = \mathbb{C} \cdot 1$) index-$4$ type
   $\mathrm{II}_1$ subfactor Jones tower on a separable Hilbert space $H$,
   together with its downward tunnel and canonical dual commutant basic
   construction (admitting a four-element unitary right Pimsner-Popa basis in
   $N'$), for which no finite family in $\bigcup_{k \ge 0} (N' \cap M_k)$
   is a right Pimsner-Popa basis of $M_0' \subseteq N'$ with respect to
   $e_{\mathrm{dual}}$ or any other dual basic construction realization.
   The canonical level-$k$ projection $P_k = \sum_i \nu_i^*
   e_{\mathrm{dual}} \nu_i$ satisfies $\mathrm{tr}(P_0) = 1/4$ and
   $\mathrm{tr}(P_k) = 1 - 2^{-(k + 1)} < 1$ for all $k \ge 1$, and at
   every level $K$ there exists $0 \ne w \in N' \cap M_{K + 1}$ with
   $E_{M_0'}(w \mu^*) = 0$ for all $\mu \in N' \cap M_K$.
2. **Level-$k$ equivalence, realization invariance, and Bratteli central-defect
   formula (`level_relCommBasis_tfae`,
   `higherRelCommBasis_iff_exists_dualBasicConstruction`,
   `multiMatrix_central_defect_formula`).** For every level $k \ge 0$ with a
   finite slice right basis $\{ \nu_i \} \subset N' \cap M_k$ of
   $(M_0' \cap M_k \subseteq N' \cap M_k, E_{M_0'})$, the existence of a
   finite right Pimsner-Popa basis of $M_0' \subseteq N'$ in $N' \cap M_k$ is
   independent of the dual basic construction realization and equivalent to:
   (i) algebraic left $M_0'$-module generation $N' = \mathrm{span}(M_0'
   (N' \cap M_k))$; (ii) $P_k = 1$, equivalently $\lambda^{-1} \sum_i
   \nu_i^* \nu_i = 1$, equivalently $\mathrm{tr}(P_k) = 1$; and (iii)
   slice basic-construction surjectivity $N_{-1}' \cap M_k =
   \mathrm{span}((N' \cap M_k) e_{\mathrm{sub}} (N' \cap M_k))$. On a
   multi-matrix slice $\bigoplus_a M_{m_a}(\mathbb{C}) \subseteq
   \bigoplus_b M_{n_b}(\mathbb{C})$ with Bratteli matrix $\Lambda$ and
   minimal-projection traces $w, v$, we prove $\lambda^{-1} \sum_i
   \nu_i^* \nu_i = \sum_b ((\sum_a \Lambda_{a, b} w_a) / (\lambda v_b))
   z_b$ and $\mathrm{tr}(P_k) = \lambda^{-1} \sum_{a, b} n_b
   \Lambda_{a, b} w_a$.
3. **Finite-depth equivalence and exact depth trichotomy
   (`principalGraph_finiteDepth_iff_and_trichotomy`).** For every standard
   finite-index subfactor principal/dual principal graph system
   $(\Gamma, \Gamma')$, one has $\mathrm{tr}(P_k) \in (0, 1]$ with
   $\mathrm{tr}(P_k) = 1$ if and only if $\Gamma'$ has depth at most
   $k + 1$; hence some $k$ satisfies $\mathrm{tr}(P_k) = 1$ if and only if
   $\Gamma$ has finite depth $d < \infty$, in which case $k_{\min} = d' - 1
   \in \{ d - 2, d - 1, d \}$. In particular $k_{\min} \le d$ always
   (answering the bonus question affirmatively), and $k_{\min} \le d - 1$
   whenever $d$ is even.
4. **Sharp finite-depth realizations (`exists_irreducible_dihedral_sharp_level`,
   `exists_subgroup_A4_C2_sharp_bonus_and_lower_bound`).** For every $d \ge 2$,
   an irreducible index-$4$ finite-dihedral $D_d$ type $\mathrm{II}_1$
   subfactor Jones tower realizes $k_{\min} = d - 1$ with
   $\mathrm{tr}(P_0) = 1/4$, $\mathrm{tr}(P_k) = 1 - 2^{-(k + 1)}$ for
   $1 \le k < d - 1$, and $P_k = 1$ for $k \ge d - 1$. For the index-$6$
   inclusion $C_2 < A_4$, a single subgroup $\mathrm{II}_1$ subfactor Jones
   tower yields both a depth-$3$ (dual-depth-$4$) irreducible index-$6$
   subfactor with $k_{\min} = 3 = d$ and traces $(1/6, 2/3, 8/9, 1)$
   (proving sharpness of $k \le d$) and its dual depth-$4$ (dual-depth-$3$)
   irreducible index-$6$ subfactor with $k_{\min} = 2 = d - 2$ and traces
   $(1/6, 2/3, 1)$ (attaining the lower bound $d - 2$).

## Key declarations in `Mathoverflow322569.lean`

All declarations reside in namespace `Mathoverflow322569` inside
[`Mathoverflow322569.lean`](Mathoverflow322569.lean) (`7529` lines;
`0` `sorry`, `0` custom axioms, `0` `decide`/`native_decide`, `0` heartbeat
overrides; standard axioms `propext`, `Classical.choice`, `Quot.sound` only).

| Declaration | Kind | Line | Role |
| :--- | :--- | ---: | :--- |
| `IsNormalTracialStateOn` | `def` | `#L65` | Faithful ultraweakly continuous tracial state on a von Neumann algebra |
| `IsII1Factor` | `def` | `#L78` | Infinite-dimensional factor with faithful normal tracial state |
| `IsConditionalExpectation` | `def` | `#L86` | Faithful positive unital bimodule conditional expectation |
| `IsJonesBasicConstruction` | `def` | `#L101` | Jones basic construction $(A \le B \le C, E, e)$ with $(B \cup \{e\})'' = C$ |
| `IsRightPimsnerPopaBasis` | `def` | `#L116` | Finite family $\lambda$ in $B$ with $\sum_i \lambda_i^* e \lambda_i = 1$ |
| `IsFiniteIndexJonesTower` | `def` | `#L125` | Finite-index Markov Jones tower $N \le M_0 \le M_1 \le \cdots$ of $\mathrm{II}_1$ factors |
| `IsDualCommutantBasicConstruction` | `def` | `#L145` | Finite-index dual basic construction $(M_0' \le N' \le C', E_{\mathrm{dual}}, e_{\mathrm{dual}})$ |
| `HasHigherRelCommBasis` | `def` | `#L157` | Finite right Pimsner-Popa basis of $M_0' \le N'$ drawn from $\bigcup_k (N' \cap M_k)$ |
| `HasLevelRelCommBasis` | `def` | `#L166` | Finite right Pimsner-Popa basis of $M_0' \le N'$ contained in $N' \cap M_k$ |
| `mathoverflow_322569` | `def` | `#L177` | Proposition encoding the main question of MathOverflow 322569 |
| `IsDownwardTunnel` | `def` | `#L190` | Downward Markov tunnel $N_{-1} \le N \le M_0$ with primal and dual bases |
| `IsSliceRightBasis` | `def` | `#L203` | Finite right basis of $(M_0' \cap M_k \le N' \cap M_k, E_{\mathrm{dual}})$ |
| `MultiMatrixSlice` | `structure` | `#L214` | Multi-matrix commuting-square slice with Bratteli matrix $\Lambda$ and traces $w, v$ |
| `PrincipalGraphSystem` | `structure` | `#L293` | Four-sector bimodule fusion system of $(\Gamma, \Gamma')$ with Frobenius reciprocity |
| `PrincipalGraphSystem.levelProjectionTrace` | `def` | `#L427` | Graph-theoretic level-$k$ canonical projection trace $\mathrm{tr}(P_k)$ |
| `level_relCommBasis_tfae` | `theorem` | `#L905` | Four-way level-$k$ Pimsner-Popa basis characterization and stabilization |
| `higherRelCommBasis_iff_exists_dualBasicConstruction` | `theorem` | `#L1018` | Invariance under the choice of dual basic construction realization |
| `multiMatrix_central_defect_formula` | `theorem` | `#L1065` | Multi-matrix Bratteli central-defect operator, trace, and saturation criterion |
| `principalGraph_finiteDepth_iff_and_trichotomy` | `theorem` | `#L1458` | Finite-depth equivalence and exact minimum level $k_{\min} = d' - 1 \le d$ |
| `IsCanonicalLevelProjection` | `def` | `#L2138` | Self-adjoint slice projection $P_k = \sum_i \nu_i^* e_{\mathrm{dual}} \nu_i$ fixing $(N' \cap M_k) e_{\mathrm{dual}}$ |
| `exists_irreducible_index_four_counterexample` | `theorem` | `#L3992` | Irreducible index-$4$ $D_\infty$ $\mathrm{II}_1$ subfactor counterexample with $\mathrm{tr}(P_k) = 1 - 2^{-(k+1)}$ |
| `not_mathoverflow_322569` | `theorem` | `#L4208` | Negative resolution $\neg\,\mathtt{mathoverflow\_322569}$ |
| `exists_irreducible_dihedral_sharp_level` | `theorem` | `#L4228` | Irreducible index-$4$ $D_d$ ($d \ge 2$) $\mathrm{II}_1$ subfactor towers with $k_{\min} = d - 1$ |
| `exists_subgroup_A4_C2_sharp_bonus_and_lower_bound` | `theorem` | `#L7369` | Index-$6$ $A_4 > C_2$ primal ($k_{\min} = 3 = d$) and dual ($k_{\min} = 2 = d - 2$) towers |

## Repository layout

- `Mathoverflow322569.lean` (`7529` lines): complete Lean 4 proof and axiom audit.
- `Challenge.lean` (`666` lines), `Solution.lean` (`3` lines), `comparator.json`:
  independent kernel-level [`comparator`](https://github.com/leanprover/comparator) harness
  verifying all eight exported theorems against `{"propext", "Classical.choice", "Quot.sound"}`.
- `paper/mathoverflow_322569.tex`, `paper/mathoverflow_322569.pdf`: companion AMS LaTeX paper.
- `formalization.yaml`: Palomar `v0.4` metadata manifest.
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/`: Lake and doc-gen4 configuration
  pinned to `leanprover/lean4:v4.35.0-rc2`.
- `scripts/`, `test/`, `.github/workflows/`: source hygiene, schema validation, comparator, and CI workflows.

## Building and verifying

```bash
lake exe cache get
lake build
./scripts/check-lean-sources.py
bundle exec ruby scripts/validate-formalization.rb formalization.yaml
bundle exec ruby test/validate_formalization_test.rb
./scripts/verify-comparator.sh
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)).
