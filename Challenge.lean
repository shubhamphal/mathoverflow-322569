module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic

@[expose] public section

set_option maxSynthPendingDepth 3

namespace Mathoverflow322569

/-- A functional `tr : (H →L[ℂ] H) → ℂ` restricts to a faithful normal (ultraweakly continuous)
tracial state on a von Neumann algebra `A`. -/
def IsNormalTracialStateOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ) : Prop :=
  tr 1 = 1 ∧
    (∀ x ∈ A, ∀ y ∈ A, tr (x + y) = tr x + tr y) ∧
    (∀ (c : ℂ), ∀ x ∈ A, tr (c • x) = c * tr x) ∧
    (∀ x ∈ A, 0 ≤ (tr (star x * x)).re ∧ (tr (star x * x)).im = 0) ∧
    (∀ x ∈ A, tr (star x * x) = 0 → x = 0) ∧
    (∀ x ∈ A, ∀ y ∈ A, tr (x * y) = tr (y * x)) ∧
    ∃ xi : ℕ → H, Summable (fun n => ‖xi n‖ ^ 2) ∧
      ∀ x ∈ A, HasSum (fun n => @inner ℂ H _ (xi n) (x (xi n))) (tr x)

/-- A von Neumann algebra `A` on `H` is a type `II_1` factor: it has trivial center `ℂ • 1`, is
infinite-dimensional over `ℂ`, and admits a faithful normal tracial state. -/
def IsII1Factor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : VonNeumannAlgebra H) : Prop :=
  (∀ z : H →L[ℂ] H, z ∈ A → z ∈ A.commutant → ∃ c : ℂ, z = c • 1) ∧
    ¬ Module.Finite ℂ A.toSubalgebra ∧
    ∃ tr : (H →L[ℂ] H) → ℂ, IsNormalTracialStateOn A tr

/-- `E` restricts to a faithful positive unital `A`-`A`-bimodule conditional expectation from a von
Neumann algebra `B` onto a unital von Neumann subalgebra `A ≤ B`. -/
def IsConditionalExpectation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A B : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  A ≤ B ∧
    (∀ x ∈ B, E x ∈ A) ∧
    (∀ a ∈ A, E a = a) ∧
    (∀ x ∈ B, ∀ y ∈ B, E (x + y) = E x + E y) ∧
    (∀ (c : ℂ), ∀ x ∈ B, E (c • x) = c • E x) ∧
    (∀ x ∈ B, E (star x) = star (E x)) ∧
    (∀ a₁ ∈ A, ∀ x ∈ B, ∀ a₂ ∈ A, E (a₁ * x * a₂) = a₁ * E x * a₂) ∧
    (∀ x ∈ B, ∀ xi : H, 0 ≤ (@inner ℂ H _ xi (E (star x * x) xi)).re) ∧
    (∀ x ∈ B, E (star x * x) = 0 → x = 0)

/-- `(A ≤ B ≤ C, e)` is a Jones basic construction with respect to the conditional expectation `E`:
`e ∈ C` is an orthogonal projection commuting with `A`, implementing `E` via `e x e = E(x) e`,
separating `A`, and generating `C` together with `B` as a von Neumann algebra. -/
def IsJonesBasicConstruction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A B C : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    (e : H →L[ℂ] H) : Prop :=
  IsConditionalExpectation A B E ∧
    B ≤ C ∧
    e ∈ C ∧
    star e = e ∧
    e * e = e ∧
    (∀ a ∈ A, e * a = a * e) ∧
    (∀ x ∈ B, e * x * e = E x * e) ∧
    (∀ a ∈ A, a * e = 0 → a = 0) ∧
    Set.centralizer (Set.centralizer ((B : Set (H →L[ℂ] H)) ∪ {e})) = (C : Set (H →L[ℂ] H))

/-- A finite family `lam : Fin m → H →L[ℂ] H` in `B` is a right Pimsner-Popa basis with respect to
the Jones projection `e` if `∑ i, star (lam i) * e * lam i = 1`. -/
def IsRightPimsnerPopaBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : VonNeumannAlgebra H) (e : H →L[ℂ] H) {m : ℕ}
    (lam : Fin m → H →L[ℂ] H) : Prop :=
  (∀ i : Fin m, lam i ∈ B) ∧ ∑ i : Fin m, star (lam i) * e * lam i = 1

/-- A finite-index Markov Jones tower `N ≤ M 0 ≤ M 1 ≤ M 2 ≤ ...` of type `II_1` factors on `H`
of Jones index `idx ≥ 1`, with compatible faithful normal Markov trace `tr`, trace-preserving
conditional expectations `E k`, Jones projections `e k ∈ M (k + 1)`, and a finite right
Pimsner-Popa basis at every step. -/
def IsFiniteIndexJonesTower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H)
    (tr : (H →L[ℂ] H) → ℂ) (E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (e : ℕ → H →L[ℂ] H)
    (idx : ℝ) : Prop :=
  1 ≤ idx ∧
    IsII1Factor N ∧
    (∀ k : ℕ, IsII1Factor (M k)) ∧
    IsNormalTracialStateOn N tr ∧
    (∀ k : ℕ, IsNormalTracialStateOn (M k) tr) ∧
    IsJonesBasicConstruction N (M 0) (M 1) (E 0) (e 0) ∧
    (∀ k : ℕ, IsJonesBasicConstruction (M k) (M (k + 1)) (M (k + 2)) (E (k + 1)) (e (k + 1))) ∧
    (∀ k : ℕ, ∀ x ∈ M k, tr (E k x) = tr x) ∧
    (∀ k : ℕ, ∀ x ∈ M k, tr (x * e k) = ((idx⁻¹ : ℝ) : ℂ) * tr x) ∧
    (∀ k : ℕ, ∃ (m : ℕ) (lam : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis (M k) (e k) lam)

/-- `(M0.commutant ≤ N.commutant ≤ C', eDual)` is a finite-index Jones basic construction for the
commutant inclusion `M0' ≤ N'` associated to the canonical Pimsner-Popa dual conditional
expectation `EDual(y) = idx⁻¹ • ∑ i, star (lam i) * y * lam i`, admitting a Markov dual
conditional expectation `EN : C' → N'` with `EN(eDual) = idx⁻¹ • 1` and a finite right
Pimsner-Popa basis in `N'`. -/
def IsDualCommutantBasicConstruction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M0 C' : VonNeumannAlgebra H) (e0 : H →L[ℂ] H) (idx : ℝ)
    (EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDual : H →L[ℂ] H) : Prop :=
  IsJonesBasicConstruction M0.commutant N.commutant C' EDual eDual ∧
    (∀ (m : ℕ) (lam : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis M0 e0 lam →
      ∀ y ∈ N.commutant, EDual y = ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin m, star (lam i) * y * lam i) ∧
    (∃ EN : (H →L[ℂ] H) → (H →L[ℂ] H),
      IsConditionalExpectation N.commutant C' EN ∧ EN eDual = ((idx⁻¹ : ℝ) : ℂ) • 1) ∧
    (∃ (m : ℕ) (mu : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis N.commutant eDual mu)

/-- The commutant inclusion `(M 0)' ≤ N'` admits a finite right Pimsner-Popa basis (with respect
to `eDual`) each of whose elements lies in some higher relative commutant `N' ∩ M k`. -/
def HasHigherRelCommBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H)
    (eDual : H →L[ℂ] H) : Prop :=
  ∃ (m : ℕ) (mu : Fin m → H →L[ℂ] H),
    IsRightPimsnerPopaBasis N.commutant eDual mu ∧
      ∀ j : Fin m, ∃ k : ℕ, mu j ∈ N.commutant ∧ mu j ∈ M k

/-- The commutant inclusion `(M 0)' ≤ N'` admits a finite right Pimsner-Popa basis (with respect
to `eDual`) contained in the fixed higher relative commutant `N' ∩ M k`. -/
def HasLevelRelCommBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H)
    (eDual : H →L[ℂ] H) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (mu : Fin m → H →L[ℂ] H),
    IsRightPimsnerPopaBasis N.commutant eDual mu ∧
      ∀ j : Fin m, mu j ∈ N.commutant ∧ mu j ∈ M k

/-- The proposition corresponding to the main question of MathOverflow #322569: every finite-index
unital inclusion `N ≤ M 0` of type `II_1` factors with Markov Jones tower `M` and dual commutant
basic construction `(M 0)' ≤ N' ≤ C'` admits a finite right Pimsner-Popa basis drawn from the
union of the higher relative commutants `⋃ k, (N' ∩ M k)`. -/
def mathoverflow_322569 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ)
    (E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (e : ℕ → H →L[ℂ] H) (idx : ℝ)
    (C' : VonNeumannAlgebra H) (EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDual : H →L[ℂ] H),
    IsFiniteIndexJonesTower N M tr E e idx →
    IsDualCommutantBasicConstruction N (M 0) C' (e 0) idx EDual eDual →
    HasHigherRelCommBasis N M eDual

/-- A downward tunnel step `(Nsub ≤ N ≤ M0, eSub)` for a finite-index `II_1` factor inclusion
`N ≤ M0` of index `idx`, with trace-preserving conditional expectation `ESub : N → Nsub`, Markov
trace `tr (x * eSub) = idx⁻¹ * tr x`, a finite right Pimsner-Popa basis of `N` over `Nsub`, and a
finite right Pimsner-Popa basis of `N'` over `M0'` with respect to `eSub`. -/
def IsDownwardTunnel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Nsub N M0 : VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ)
    (ESub : (H →L[ℂ] H) → (H →L[ℂ] H)) (eSub : H →L[ℂ] H) (idx : ℝ) : Prop :=
  IsII1Factor Nsub ∧
    IsNormalTracialStateOn Nsub tr ∧
    IsJonesBasicConstruction Nsub N M0 ESub eSub ∧
    (∀ x ∈ N, tr (ESub x) = tr x) ∧
    (∀ x ∈ N, tr (x * eSub) = ((idx⁻¹ : ℝ) : ℂ) * tr x) ∧
    (∃ (q : ℕ) (gam : Fin q → H →L[ℂ] H), IsRightPimsnerPopaBasis N eSub gam) ∧
    (∃ (r : ℕ) (beta : Fin r → H →L[ℂ] H), IsRightPimsnerPopaBasis N.commutant eSub beta)

/-- A finite family `nu : Fin r → H →L[ℂ] H` in `N' ∩ M_k` is a right Pimsner-Popa basis of the
finite-dimensional commuting-square slice `(M_0' ∩ M_k ≤ N' ∩ M_k)` with respect to `EDual`. -/
def IsSliceRightBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N Mk : VonNeumannAlgebra H) (EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) {r : ℕ}
    (nu : Fin r → H →L[ℂ] H) : Prop :=
  (∀ i : Fin r, nu i ∈ N.commutant ∧ nu i ∈ Mk) ∧
    ∀ x : H →L[ℂ] H, x ∈ N.commutant → x ∈ Mk →
      x = ∑ i : Fin r, star (nu i) * EDual (nu i * x)

/-- A finite-dimensional multi-matrix inclusion data realizing a commuting-square slice
`A_k = ⨁_{a : Fin p} M_{m a}(ℂ) ⊆ B_k = ⨁_{b : Fin q} M_{n b}(ℂ)` inside `N' ∩ M_k`, with
Bratteli multiplicity matrix `Lambda a b`, minimal-projection traces `w a > 0` and `v b > 0`, and
matrix units `eA` and `eB` compatible with `tr` and `EDual`. -/
structure MultiMatrixSlice {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M0 Mk : VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ)
    (EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) where
  /-- Number of simple matrix summands of `M_0' ∩ M_k`. -/
  p : ℕ
  /-- Number of simple matrix summands of `N' ∩ M_k`. -/
  q : ℕ
  /-- Matrix sizes of the simple summands of `M_0' ∩ M_k` (all positive). -/
  m : Fin p → ℕ
  /-- Matrix sizes of the simple summands of `N' ∩ M_k`. -/
  n : Fin q → ℕ
  /-- Bratteli inclusion multiplicity of summand `a` of `M_0' ∩ M_k` in summand `b` of
  `N' ∩ M_k`. -/
  Lambda : Fin p → Fin q → ℕ
  /-- Minimal-projection trace of summand `a` of `M_0' ∩ M_k`. -/
  w : Fin p → ℝ
  /-- Minimal-projection trace of summand `b` of `N' ∩ M_k`. -/
  v : Fin q → ℝ
  /-- Positivity of matrix sizes `m a`. -/
  hm_pos : ∀ a : Fin p, 0 < m a
  /-- Positivity of matrix sizes `n b`. -/
  hn_pos : ∀ b : Fin q, 0 < n b
  /-- Positivity of minimal-projection traces `w a`. -/
  hw_pos : ∀ a : Fin p, 0 < w a
  /-- Positivity of minimal-projection traces `v b`. -/
  hv_pos : ∀ b : Fin q, 0 < v b
  /-- Bratteli trace compatibility `w a = ∑ b, Lambda a b * v b`. -/
  hw_eq : ∀ a : Fin p, w a = ∑ b : Fin q, (Lambda a b : ℝ) * v b
  /-- Trace normalization `∑ b, n b * v b = 1`. -/
  hv_sum : ∑ b : Fin q, (n b : ℝ) * v b = 1
  /-- Equivalence decomposing each index of `M_{n b}(ℂ)` into `(a, i, s)` with `i : Fin (m a)` and
  `s : Fin (Lambda a b)`. -/
  decomp : ∀ b : Fin q, (Σ a : Fin p, Fin (m a) × Fin (Lambda a b)) ≃ Fin (n b)
  /-- Matrix units of summand `a` of `M_0' ∩ M_k`. -/
  eA : ∀ a : Fin p, Fin (m a) → Fin (m a) → H →L[ℂ] H
  /-- Matrix units of summand `b` of `N' ∩ M_k`. -/
  eB : ∀ b : Fin q, Fin (n b) → Fin (n b) → H →L[ℂ] H
  /-- Membership of `eA` in `M_0' ∩ M_k`. -/
  heA_mem : ∀ (a : Fin p) (i j : Fin (m a)), eA a i j ∈ M0.commutant ∧ eA a i j ∈ Mk
  /-- Membership of `eB` in `N' ∩ M_k`. -/
  heB_mem : ∀ (b : Fin q) (alpha beta : Fin (n b)),
    eB b alpha beta ∈ N.commutant ∧ eB b alpha beta ∈ Mk
  /-- Adjoint law for `eB`. -/
  heB_star : ∀ (b : Fin q) (alpha beta : Fin (n b)), star (eB b alpha beta) = eB b beta alpha
  /-- Multiplication law for `eB` within a summand. -/
  heB_mul_same : ∀ (b : Fin q) (alpha beta gamma delta : Fin (n b)),
    eB b alpha beta * eB b gamma delta = if beta = gamma then eB b alpha delta else 0
  /-- Orthogonality of `eB` across distinct summands. -/
  heB_mul_diff : ∀ (b₁ b₂ : Fin q), b₁ ≠ b₂ → ∀ (alpha beta : Fin (n b₁))
    (gamma delta : Fin (n b₂)), eB b₁ alpha beta * eB b₂ gamma delta = 0
  /-- Partition of unity `∑ b, ∑ beta, eB b beta beta = 1`. -/
  heB_one : ∑ b : Fin q, ∑ beta : Fin (n b), eB b beta beta = 1
  /-- Trace of diagonal matrix units `tr (eB b beta beta) = v b`. -/
  heB_tr : ∀ (b : Fin q) (beta : Fin (n b)), tr (eB b beta beta) = (v b : ℂ)
  /-- Bratteli embedding formula `eA a i j = ∑ b, ∑ s, eB b (decomp (a, i, s)) (decomp (a, j, s))`.
  -/
  heA_embed : ∀ (a : Fin p) (i j : Fin (m a)), eA a i j = ∑ b : Fin q, ∑ s : Fin (Lambda a b),
      eB b (decomp b ⟨a, (i, s)⟩) (decomp b ⟨a, (j, s)⟩)
  /-- Conditional expectation formula on matrix units `eB`. -/
  hEDual_eB : ∀ (b : Fin q) (a₁ a₂ : Fin p) (i : Fin (m a₁)) (j : Fin (m a₂))
    (s₁ : Fin (Lambda a₁ b)) (s₂ : Fin (Lambda a₂ b)),
    ∀ h : a₁ = a₂, EDual (eB b (decomp b ⟨a₁, (i, s₁)⟩) (decomp b ⟨a₂, (j, s₂)⟩)) =
        if (h ▸ s₁ : Fin (Lambda a₂ b)) = s₂ then
          (((v b / w a₂ : ℝ) : ℂ)) • eA a₂ (h ▸ i) j
        else 0
  /-- Vanishing of `EDual` on cross-block matrix units `a₁ ≠ a₂`. -/
  hEDual_eB_ne : ∀ (b : Fin q) (a₁ a₂ : Fin p), a₁ ≠ a₂ →
    ∀ (i : Fin (m a₁)) (j : Fin (m a₂)) (s₁ : Fin (Lambda a₁ b)) (s₂ : Fin (Lambda a₂ b)),
      EDual (eB b (decomp b ⟨a₁, (i, s₁)⟩) (decomp b ⟨a₂, (j, s₂)⟩)) = 0
  /-- Linear spanning of `N' ∩ M_k` by the matrix units `eB`. -/
  heB_span : ∀ x : H →L[ℂ] H, x ∈ N.commutant → x ∈ Mk →
    ∃ c : ∀ b : Fin q, Fin (n b) → Fin (n b) → ℂ,
      x = ∑ b : Fin q, ∑ alpha : Fin (n b), ∑ beta : Fin (n b), c b alpha beta • eB b alpha beta

/-- Standard alternating bimodule / principal-and-dual-principal graph data `(Gamma, Gamma')` of a
finite-index `II_1` subfactor `N ≤ M` of index `idx ≥ 1`, capturing the four irreducible bimodule
sectors (`NN`, `NM`, `MN`, `MM`), quantum dimensions, right/left fusion multiplicities with
Frobenius reciprocity, Perron-Frobenius dimension laws, and odd-level contragredient bijection
`NM ≃ MN`. -/
structure PrincipalGraphSystem where
  /-- Jones index `idx = [M : N]`. -/
  idx : ℝ
  /-- `1 ≤ idx`. -/
  hidx : 1 ≤ idx
  /-- Simple `N`-`N` bimodules (even vertices of the principal graph `Gamma`). -/
  NN : Type
  /-- Simple `N`-`M` bimodules (odd vertices of `Gamma`). -/
  NM : Type
  /-- Simple `M`-`N` bimodules (odd vertices of the dual principal graph `Gamma'`). -/
  MN : Type
  /-- Simple `M`-`M` bimodules (even vertices of `Gamma'`). -/
  MM : Type
  /-- Trivial `N`-`N` bimodule (root `*_N` of `Gamma`). -/
  rootN : NN
  /-- Trivial `M`-`M` bimodule (root `*_M` of `Gamma'`). -/
  rootM : MM
  /-- Positive quantum dimensions on the four sectors (normalized so `dNN rootN = dMM rootM = 1`).
  -/
  dNN : NN → ℝ
  /-- Quantum dimensions of simple `N`-`M` bimodules. -/
  dNM : NM → ℝ
  /-- Quantum dimensions of simple `M`-`N` bimodules. -/
  dMN : MN → ℝ
  /-- Quantum dimensions of simple `M`-`M` bimodules. -/
  dMM : MM → ℝ
  /-- Strict positivity of quantum dimensions. -/
  hd_pos : (∀ x, 0 < dNN x) ∧ (∀ x, 0 < dNM x) ∧ (∀ x, 0 < dMN x) ∧ (∀ x, 0 < dMM x)
  /-- Unit normalization of the root objects. -/
  hd_root : dNN rootN = 1 ∧ dMM rootM = 1
  /-- Principal graph fusion multiplicity `dim Hom(b, a ⊗_N X)` for `a : NN`, `b : NM`. -/
  gRight : NN → NM → ℕ
  /-- Dual principal graph fusion multiplicity `dim Hom(b, a ⊗_M Xbar)` for `a : MM`, `b : MN`. -/
  gpRight : MM → MN → ℕ
  /-- Left fusion multiplicity `dim Hom(b, X ⊗_M a)` for `a : MM`, `b : NM`. -/
  leftEven : MM → NM → ℕ
  /-- Left fusion multiplicity `dim Hom(b, X ⊗_M a)` for `a : MN`, `b : NN`. -/
  leftOdd : MN → NN → ℕ
  /-- Row-finiteness and Perron-Frobenius law on `Gamma` and `Gamma'` for left fusion (Frobenius
  reciprocity): for every `b : NM`, `leftEven · b` has finite support and
  `∑ᶠ a, leftEven a b * dMM a = √idx * dNM b`, and analogously across all four transitions. -/
  hfin_gR : ∀ a : NN, (Function.support (gRight a)).Finite
  /-- Finite support of `gRight · b`. -/
  hfin_gL : ∀ b : NM, (Function.support (fun a => gRight a b)).Finite
  /-- Finite support of `gpRight a`. -/
  hfin_gpR : ∀ a : MM, (Function.support (gpRight a)).Finite
  /-- Finite support of `gpRight · b`. -/
  hfin_gpL : ∀ b : MN, (Function.support (fun a => gpRight a b)).Finite
  /-- Finite support of `leftEven a`. -/
  hfin_leR : ∀ a : MM, (Function.support (leftEven a)).Finite
  /-- Finite support of `leftEven · b`. -/
  hfin_leL : ∀ b : NM, (Function.support (fun a => leftEven a b)).Finite
  /-- Finite support of `leftOdd a`. -/
  hfin_loR : ∀ a : MN, (Function.support (leftOdd a)).Finite
  /-- Finite support of `leftOdd · b`. -/
  hfin_loL : ∀ b : NN, (Function.support (fun a => leftOdd a b)).Finite
  /-- Exact multiplicity `mX k` of simple objects in the alternating tensor power `X_k`:
  even `k = 2r` lives in `NN`, odd `k = 2r + 1` lives in `NM`. -/
  mXEven : ℕ → NN → ℕ
  /-- Multiplicity of simple `NM` objects in `X_{2r + 1}`. -/
  mXOdd : ℕ → NM → ℕ
  /-- Multiplicity of simple `MM` objects in `Y_{2r}`. -/
  mYEven : ℕ → MM → ℕ
  /-- Multiplicity of simple `MN` objects in `Y_{2r + 1}`. -/
  mYOdd : ℕ → MN → ℕ
  /-- Base step `X_0 = rootN` and `Y_0 = rootM`. -/
  hmX0 : mXEven 0 rootN = 1 ∧ ∀ a : NN, a ≠ rootN → mXEven 0 a = 0
  /-- Base step `Y_0 = rootM`. -/
  hmY0 : mYEven 0 rootM = 1 ∧ ∀ a : MM, a ≠ rootM → mYEven 0 a = 0
  /-- Right-tensoring recurrence on `Gamma`: `X_{2r + 1} = X_{2r} ⊗_N X` and
  `X_{2r + 2} = X_{2r + 1} ⊗_M Xbar`. -/
  hmX_odd : ∀ (r : ℕ) (b : NM), mXOdd r b = ∑ᶠ a : NN, mXEven r a * gRight a b
  /-- Even right-tensoring recurrence on `Gamma`. -/
  hmX_even : ∀ (r : ℕ) (a : NN), mXEven (r + 1) a = ∑ᶠ b : NM, mXOdd r b * gRight a b
  /-- Right-tensoring recurrence on `Gamma'`: `Y_{2r + 1} = Y_{2r} ⊗_M Xbar` and
  `Y_{2r + 2} = Y_{2r + 1} ⊗_N X`. -/
  hmY_odd : ∀ (r : ℕ) (b : MN), mYOdd r b = ∑ᶠ a : MM, mYEven r a * gpRight a b
  /-- Even right-tensoring recurrence on `Gamma'`. -/
  hmY_even : ∀ (r : ℕ) (a : MM), mYEven (r + 1) a = ∑ᶠ b : MN, mYOdd r b * gpRight a b
  /-- Bimodule associativity `X_{2r + 1} = X ⊗_M Y_{2r}` and `X_{2r + 2} = X ⊗_M Y_{2r + 1}`. -/
  hassoc_even : ∀ (r : ℕ) (b : NM), mXOdd r b = ∑ᶠ a : MM, mYEven r a * leftEven a b
  /-- Odd bimodule associativity `X_{2r + 2} = X ⊗_M Y_{2r + 1}`. -/
  hassoc_odd : ∀ (r : ℕ) (b : NN), mXEven (r + 1) b = ∑ᶠ a : MN, mYOdd r a * leftOdd a b
  /-- Dual bimodule associativity `Y_{2r + 2} = Xbar ⊗_N X_{2r + 1}` and
  `Y_{2r + 3} = Xbar ⊗_N X_{2r + 2}` (Frobenius reciprocity). -/
  hdual_even : ∀ (r : ℕ) (a : MM), mYEven (r + 1) a = ∑ᶠ b : NM, mXOdd r b * leftEven a b
  /-- Odd dual bimodule associativity `Y_{2r + 3} = Xbar ⊗_N X_{2r + 2}`. -/
  hdual_odd : ∀ (r : ℕ) (a : MN), mYOdd (r + 1) a = ∑ᶠ b : NN, mXEven (r + 1) b * leftOdd a b
  /-- Perron-Frobenius quantum-dimension laws on `Gamma`, `Gamma'`, and left fusion. -/
  hpf_gR : ∀ a : NN, ∑ᶠ b : NM, (gRight a b : ℝ) * dNM b = Real.sqrt idx * dNN a
  /-- Odd-to-even Perron-Frobenius law on `Gamma`. -/
  hpf_gL : ∀ b : NM, ∑ᶠ a : NN, (gRight a b : ℝ) * dNN a = Real.sqrt idx * dNM b
  /-- Even-to-odd Perron-Frobenius law on `Gamma'`. -/
  hpf_gpR : ∀ a : MM, ∑ᶠ b : MN, (gpRight a b : ℝ) * dMN b = Real.sqrt idx * dMM a
  /-- Odd-to-even Perron-Frobenius law on `Gamma'`. -/
  hpf_gpL : ∀ b : MN, ∑ᶠ a : MM, (gpRight a b : ℝ) * dMM a = Real.sqrt idx * dMN b
  /-- Perron-Frobenius quantum-dimension laws for `X` and `Xbar`. -/
  hpf_leR : ∀ a : MM, ∑ᶠ b : NM, (leftEven a b : ℝ) * dNM b = Real.sqrt idx * dMM a
  /-- Dual Perron-Frobenius law on `NM → MM`. -/
  hpf_leL : ∀ b : NM, ∑ᶠ a : MM, (leftEven a b : ℝ) * dMM a = Real.sqrt idx * dNM b
  /-- Perron-Frobenius law on `MN → NN`. -/
  hpf_loR : ∀ a : MN, ∑ᶠ b : NN, (leftOdd a b : ℝ) * dNN b = Real.sqrt idx * dMN a
  /-- Dual Perron-Frobenius law on `NN → MN`. -/
  hpf_loL : ∀ b : NN, ∑ᶠ a : MN, (leftOdd a b : ℝ) * dMN a = Real.sqrt idx * dNN b
  /-- Contragredient bijection `NM ≃ MN` matching `X_{2r + 1}` with `Y_{2r + 1}`. -/
  contra : NM ≃ MN
  /-- `mYOdd r (contra b) = mXOdd r b` for all `r` and `b`. -/
  hcontra : ∀ (r : ℕ) (b : NM), mYOdd r (contra b) = mXOdd r b

/-- Principal-graph support stabilization at depth `d ≥ 1`: no new simple vertex enters `X_s` from
step `s = d + 1` onward. -/
def PrincipalGraphSystem.HasPrincipalDepthLe (G : PrincipalGraphSystem) (d : ℕ) : Prop :=
  1 ≤ d ∧
    (∀ r : ℕ, d ≤ 2 * r + 1 → ∀ a : G.NN, 0 < G.mXEven (r + 1) a → 0 < G.mXEven r a) ∧
    (∀ r : ℕ, d ≤ 2 * r + 2 → ∀ b : G.NM, 0 < G.mXOdd (r + 1) b → 0 < G.mXOdd r b)

/-- Dual-principal-graph support stabilization at dual depth `d' ≥ 1`: no new simple vertex enters
`Y_s` from step `s = d' + 1` onward. -/
def PrincipalGraphSystem.HasDualDepthLe (G : PrincipalGraphSystem) (dp : ℕ) : Prop :=
  1 ≤ dp ∧
    (∀ r : ℕ, dp ≤ 2 * r + 1 → ∀ a : G.MM, 0 < G.mYEven (r + 1) a → 0 < G.mYEven r a) ∧
    (∀ r : ℕ, dp ≤ 2 * r + 2 → ∀ b : G.MN, 0 < G.mYOdd (r + 1) b → 0 < G.mYOdd r b)

/-- Exact principal depth `d` of `G`: least `d ≥ 1` with `G.HasPrincipalDepthLe d`. -/
def PrincipalGraphSystem.IsPrincipalDepth (G : PrincipalGraphSystem) (d : ℕ) : Prop :=
  G.HasPrincipalDepthLe d ∧ ∀ d₀ : ℕ, G.HasPrincipalDepthLe d₀ → d ≤ d₀

/-- Exact dual principal depth `d'` of `G`: least `d' ≥ 1` with `G.HasDualDepthLe d'`. -/
def PrincipalGraphSystem.IsDualDepth (G : PrincipalGraphSystem) (dp : ℕ) : Prop :=
  G.HasDualDepthLe dp ∧ ∀ d₀ : ℕ, G.HasDualDepthLe d₀ → dp ≤ d₀

/-- The canonical level-`k` Pimsner-Popa projection trace `tr(P_k)` attached to a principal-graph
system `G`: for `k = 2r` it is `idx⁻¹ * ∑_{b ∈ X_{2r+1}} mXOdd r b * ∑_{a ∈ Y_{2r}} leftEven a b *
(dMM a / idx^r)`, and for `k = 2r + 1` it is the corresponding odd-level sum. -/
noncomputable def PrincipalGraphSystem.levelProjectionTrace
    (G : PrincipalGraphSystem) (k : ℕ) : ℝ :=
  if k % 2 = 0 then
    let r := k / 2
    G.idx⁻¹ * ∑ᶠ b : G.NM, (G.mXOdd r b : ℝ) *
      ∑ᶠ a : G.MM, ((min (G.mYEven r a) 1 : ℕ) : ℝ) *
        ((G.leftEven a b : ℝ) * (G.dMM a / (Real.sqrt G.idx) ^ (2 * r)))
  else
    let r := k / 2
    G.idx⁻¹ * ∑ᶠ b : G.NN, (G.mXEven (r + 1) b : ℝ) *
      ∑ᶠ a : G.MN, ((min (G.mYOdd r a) 1 : ℕ) : ℝ) *
        ((G.leftOdd a b : ℝ) * (G.dMN a / (Real.sqrt G.idx) ^ (2 * r + 1)))


section GeneralTheory
variable {H : Type*}

/-- **Theorem 1 (Four-way TFAE, monotonicity, and realization invariance for level-`k`
Pimsner-Popa bases in higher relative commutants).**
For every finite-index `II_1` subfactor Markov Jones tower `N ≤ M 0 ≤ M 1 ≤ ...` of index `idx ≥ 1`
with downward tunnel `(Nsub ≤ N ≤ M 0, eSub)` and any slice basis `nu` of
`(M_0' ∩ M_k ≤ N' ∩ M_k)` defining the canonical orthogonal projection
`Pk = ∑ i, star (nu i) * eSub * nu i ∈ Nsub' ∩ M_k`:
1. `HasLevelRelCommBasis N M eSub k` holds iff `N'` is algebraically generated over `(M 0)'` by
   `N' ∩ M_k`, iff `Pk = 1`, iff `idx⁻¹ • ∑ i, star (nu i) * nu i = 1`, iff `tr Pk = 1`, iff
   `Nsub' ∩ M_k` is algebraically spanned by `(N' ∩ M_k) * eSub * (N' ∩ M_k)`.
2. `0 ≤ (tr Pk).re ≤ 1`, `(tr Pk).im = 0`, and if `nu'` is a slice basis at any `k' ≥ k` with
   projection `Pk'`, then `Pk' * Pk = Pk` and `(tr Pk).re ≤ (tr Pk').re`.
3. For every dual commutant basic construction realization `(C', ED', eDual')` of `N ≤ M 0`,
   `HasLevelRelCommBasis N M eDual' k ↔ HasLevelRelCommBasis N M eSub k` and
   `HasHigherRelCommBasis N M eDual' ↔ HasHigherRelCommBasis N M eSub`. -/
theorem level_relCommBasis_tfae {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Nsub N : VonNeumannAlgebra H} {M : ℕ → VonNeumannAlgebra H}
    {tr : (H →L[ℂ] H) → ℂ} {E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)} {e : ℕ → H →L[ℂ] H}
    {ESub : (H →L[ℂ] H) → (H →L[ℂ] H)} {eSub : H →L[ℂ] H} {idx : ℝ}
    (hT : IsFiniteIndexJonesTower N M tr E e idx)
    (hTun : IsDownwardTunnel Nsub N (M 0) tr ESub eSub idx)
    {EDual : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hED : ∀ (m : ℕ) (lam : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis (M 0) (e 0) lam →
      ∀ y ∈ N.commutant, EDual y = ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin m, star (lam i) * y * lam i)
    {k r : ℕ} {nu : Fin r → H →L[ℂ] H} (hnu : IsSliceRightBasis N (M k) EDual nu) :
    let Pk : H →L[ℂ] H := ∑ i : Fin r, star (nu i) * eSub * nu i
    (HasLevelRelCommBasis N M eSub k ↔
        ∀ y ∈ N.commutant, ∃ (s : ℕ) (a x : Fin s → H →L[ℂ] H),
          (∀ l, a l ∈ (M 0).commutant) ∧ (∀ l, x l ∈ N.commutant ∧ x l ∈ M k) ∧
          y = ∑ l : Fin s, a l * x l) ∧
      (HasLevelRelCommBasis N M eSub k ↔ Pk = 1) ∧
      (Pk = 1 ↔ ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin r, star (nu i) * nu i = 1) ∧
      (Pk = 1 ↔ tr Pk = 1) ∧
      (Pk = 1 ↔ ∀ w : H →L[ℂ] H, w ∈ Nsub.commutant → w ∈ M k →
        ∃ (s : ℕ) (u v : Fin s → H →L[ℂ] H),
          (∀ l, u l ∈ N.commutant ∧ u l ∈ M k) ∧ (∀ l, v l ∈ N.commutant ∧ v l ∈ M k) ∧
          w = ∑ l : Fin s, u l * eSub * v l) ∧
      (0 ≤ (tr Pk).re ∧ (tr Pk).re ≤ 1 ∧ (tr Pk).im = 0) ∧
      (∀ {k' r' : ℕ} (_ : k ≤ k') (nu' : Fin r' → H →L[ℂ] H),
        IsSliceRightBasis N (M k') EDual nu' →
          (∑ j : Fin r', star (nu' j) * eSub * nu' j) * Pk = Pk ∧
            (tr Pk).re ≤ (tr (∑ j : Fin r', star (nu' j) * eSub * nu' j)).re) ∧
      (∀ (C' : VonNeumannAlgebra H) (ED' : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDual' : H →L[ℂ] H),
        IsDualCommutantBasicConstruction N (M 0) C' (e 0) idx ED' eDual' →
          (HasLevelRelCommBasis N M eDual' k ↔ HasLevelRelCommBasis N M eSub k) ∧
            (HasHigherRelCommBasis N M eDual' ↔ HasHigherRelCommBasis N M eSub)) := by
  sorry

/-- **Theorem 2 (Reduction of Palcoux's main question to finite-level stabilization and dual
finite-dimensional basic construction).**
Because the higher relative commutants `N' ∩ M_k` form an ascending chain, a finite right
Pimsner-Popa basis of `((M 0)' ≤ N')` lies in `⋃ k, (N' ∩ M_k)` if and only if it lies in a single
`N' ∩ M_k`, and (in the presence of a downward tunnel and slice bases) if and only if some
finite-dimensional triple `(M_0' ∩ M_k ≤ N' ∩ M_k ≤ Nsub' ∩ M_k, eSub)` is an algebraic basic
construction. -/
theorem higherRelCommBasis_iff_exists_dualBasicConstruction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Nsub N : VonNeumannAlgebra H}
    {M : ℕ → VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ}
    {E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)} {e : ℕ → H →L[ℂ] H}
    {ESub EDual : (H →L[ℂ] H) → (H →L[ℂ] H)} {eSub : H →L[ℂ] H} {idx : ℝ}
    (hT : IsFiniteIndexJonesTower N M tr E e idx)
    (hTun : IsDownwardTunnel Nsub N (M 0) tr ESub eSub idx)
    (hED : ∀ (m : ℕ) (lam : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis (M 0) (e 0) lam →
      ∀ y ∈ N.commutant, EDual y = ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin m, star (lam i) * y * lam i)
    (hslice : ∀ k : ℕ, ∃ (r : ℕ) (nu : Fin r → H →L[ℂ] H),
      IsSliceRightBasis N (M k) EDual nu) :
    (HasHigherRelCommBasis N M eSub ↔ ∃ k : ℕ, HasLevelRelCommBasis N M eSub k) ∧
      (HasHigherRelCommBasis N M eSub ↔
        ∃ k : ℕ, ∀ w : H →L[ℂ] H, w ∈ Nsub.commutant → w ∈ M k →
          ∃ (s : ℕ) (u v : Fin s → H →L[ℂ] H),
            (∀ l, u l ∈ N.commutant ∧ u l ∈ M k) ∧ (∀ l, v l ∈ N.commutant ∧ v l ∈ M k) ∧
            w = ∑ l : Fin s, u l * eSub * v l) := by
  sorry

/-- **Theorem 3 (Explicit multi-matrix Pimsner-Popa basis, central defect operator, and exact
Markov trace criterion).**
Given a multi-matrix commuting-square slice `S : MultiMatrixSlice N (M 0) (M k) tr EDual` of a
finite-index `II_1` subfactor tower with downward tunnel `(Nsub ≤ N ≤ M 0, eSub)` of index `idx`:
1. `S` admits an explicit finite matrix-unit slice basis `nu` of `(M_0' ∩ M_k ≤ N' ∩ M_k)`.
2. Its canonical projection `Pk = ∑ i, star (nu i) * eSub * nu i ∈ Nsub' ∩ M_k` has central defect
   `idx⁻¹ • ∑ i, star (nu i) * nu i = ∑ b, ((∑ a, Lambda a b * w a) / (idx * v b)) • z_b`,
   where `z_b = ∑ beta, eB b beta beta` are the minimal central projections of `N' ∩ M_k`.
3. Under the dual Markov trace `tr (z * eSub) = idx⁻¹ * tr z` on `N' ∩ M_k` (automatic via `EN`),
   `tr Pk = ((idx⁻¹ * ∑ b, n b * ∑ a, Lambda a b * w a : ℝ) : ℂ)`,
   and `HasLevelRelCommBasis N M eSub k` holds if and only if every simple summand `b : Fin S.q`
   saturates the central-defect identity
   `∑ a : Fin S.p, (S.Lambda a b : ℝ) * S.w a = idx * S.v b`. -/
theorem multiMatrix_central_defect_formula {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Nsub N : VonNeumannAlgebra H}
    {M : ℕ → VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ}
    {E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)} {e : ℕ → H →L[ℂ] H}
    {ESub EDual : (H →L[ℂ] H) → (H →L[ℂ] H)} {eSub : H →L[ℂ] H} {idx : ℝ}
    (hT : IsFiniteIndexJonesTower N M tr E e idx)
    (hTun : IsDownwardTunnel Nsub N (M 0) tr ESub eSub idx)
    (hED : ∀ (m : ℕ) (lam : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis (M 0) (e 0) lam →
      ∀ y ∈ N.commutant, EDual y = ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin m, star (lam i) * y * lam i)
    {k : ℕ} (S : MultiMatrixSlice N (M 0) (M k) tr EDual) :
    ∃ (r : ℕ) (nu : Fin r → H →L[ℂ] H),
      IsSliceRightBasis N (M k) EDual nu ∧
      (((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin r, star (nu i) * nu i =
        ∑ b : Fin S.q,
          ((((∑ a : Fin S.p, (S.Lambda a b : ℝ) * S.w a) / (idx * S.v b) : ℝ) : ℂ)) •
            (∑ beta : Fin (S.n b), S.eB b beta beta)) ∧
      ((∀ z : H →L[ℂ] H, z ∈ N.commutant → z ∈ M k →
          tr (z * eSub) = ((idx⁻¹ : ℝ) : ℂ) * tr z) →
        tr (∑ i : Fin r, star (nu i) * eSub * nu i) =
          (((idx⁻¹ * ∑ b : Fin S.q, (S.n b : ℝ) *
            ∑ a : Fin S.p, (S.Lambda a b : ℝ) * S.w a : ℝ) : ℂ))) ∧
      (HasLevelRelCommBasis N M eSub k ↔
        ∀ b : Fin S.q, ∑ a : Fin S.p, (S.Lambda a b : ℝ) * S.w a = idx * S.v b) := by
  sorry

/-- **Theorem 4 (Finite-depth equivalence, affirmative resolution of Palcoux's bonus question, and
exact minimum-level trichotomy `k_min = d' - 1 ∈ {d - 2, d - 1, d}`).**
For every standard subfactor principal-graph system `G : PrincipalGraphSystem`:
1. `0 < G.levelProjectionTrace k ≤ 1` and `G.levelProjectionTrace k = 1 ↔ G.HasDualDepthLe (k + 1)`
   for every `k : ℕ`.
2. **Main Question iff Finite Depth**: `(∃ k, G.levelProjectionTrace k = 1)` iff `G` has finite
   dual depth `(∃ d', G.HasDualDepthLe d')`, iff `G` has finite principal depth
   `(∃ d, G.HasPrincipalDepthLe d)`.
3. **Exact Minimum Level, Trichotomy, and Bonus Question**: Whenever `G` has finite principal depth
   `d` (`G.IsPrincipalDepth d`) and dual depth `d'` (`G.IsDualDepth d'`), one has:
   - `G.levelProjectionTrace k = 1 ↔ d' - 1 ≤ k` (so `k_min = d' - 1`);
   - `(d + 1) / 2 = (d' + 1) / 2` and `d' + 1 = d ∨ d' = d ∨ d' = d + 1`;
   - exact trichotomy `(d' - 1) + 2 = d ∨ (d' - 1) + 1 = d ∨ d' - 1 = d`;
   - in particular `d' - 1 ≤ d` and `G.levelProjectionTrace d = 1` always (resolving Palcoux's
     bonus question affirmatively), and whenever `Even d`, `d' - 1 ≤ d - 1` and
     `G.levelProjectionTrace (d - 1) = 1`. -/
theorem principalGraph_finiteDepth_iff_and_trichotomy (G : PrincipalGraphSystem) :
    (∀ k : ℕ, 0 < G.levelProjectionTrace k ∧ G.levelProjectionTrace k ≤ 1 ∧
      (G.levelProjectionTrace k = 1 ↔ G.HasDualDepthLe (k + 1))) ∧
    (((∃ k : ℕ, G.levelProjectionTrace k = 1) ↔ ∃ dp : ℕ, G.HasDualDepthLe dp) ∧
      ((∃ k : ℕ, G.levelProjectionTrace k = 1) ↔ ∃ d : ℕ, G.HasPrincipalDepthLe d)) ∧
    (∀ d : ℕ, (∃ d₀ : ℕ, G.HasPrincipalDepthLe d₀) →
      (∃ d₁ dp₁ : ℕ, G.IsPrincipalDepth d₁ ∧ G.IsDualDepth dp₁) ∧
      ∀ dp : ℕ, G.IsPrincipalDepth d → G.IsDualDepth dp →
        (∀ k : ℕ, G.levelProjectionTrace k = 1 ↔ dp - 1 ≤ k) ∧
        (d + 1) / 2 = (dp + 1) / 2 ∧
        (dp + 1 = d ∨ dp = d ∨ dp = d + 1) ∧
        ((dp - 1) + 2 = d ∨ (dp - 1) + 1 = d ∨ dp - 1 = d) ∧
        dp - 1 ≤ d ∧
        G.levelProjectionTrace d = 1 ∧
        (Even d → dp - 1 ≤ d - 1 ∧ G.levelProjectionTrace (d - 1) = 1)) := by
  sorry

/-- Canonical level-`k` slice projection predicate: a self-adjoint idempotent `Pk` of the form
`∑ i, star (nu i) * eDual * nu i` with `nu i ∈ N' ∩ M k` that absorbs `x * eDual` on the left for
every `x ∈ N' ∩ M k`. -/
def IsCanonicalLevelProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N Mk : VonNeumannAlgebra H) (eDual Pk : H →L[ℂ] H) : Prop :=
  star Pk = Pk ∧ Pk * Pk = Pk ∧
    (∃ (r : ℕ) (nu : Fin r → H →L[ℂ] H),
      (∀ i : Fin r, nu i ∈ N.commutant ∧ nu i ∈ Mk) ∧
      Pk = ∑ i : Fin r, star (nu i) * eDual * nu i) ∧
    ∀ x : H →L[ℂ] H, x ∈ N.commutant → x ∈ Mk → Pk * (x * eDual) = x * eDual

end GeneralTheory

/-- **Theorem 5 (Irreducible index-`4` Bisch-Haagerup `D_infinity` counterexample).**
There exists an irreducible index-`4` inclusion `N ≤ M 0` of type `II_1` factors on a complex
Hilbert space `H` with full Markov Jones tower `M`, downward tunnel `Nsub`, and canonical dual
commutant basic construction `(M 0)' ≤ N' ≤ Nsub'` such that:
1. `(M 0)' ≤ N'` admits no finite right Pimsner-Popa basis from `⋃ k, (N' ∩ M k)` (for `eDual`, and
   likewise for every dual basic construction realization `(C₁', ED₁, e₁)`);
2. for every `K : ℕ`, there is an explicit nonzero element `w ∈ N' ∩ M (K + 1)` strictly
   `EDual`-orthogonal to `N' ∩ M K` (`EDual (w * star mu) = 0` for all `mu ∈ N' ∩ M K`);
3. the canonical level-`k` slice projections `P k` satisfy `tr (P 0) = 1 / 4` and
   `tr (P k) = 1 - (1 / 2) ^ (k + 1)` for every `k ≥ 1`. -/
theorem exists_irreducible_index_four_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (Nsub N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ)
      (E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (e : ℕ → H →L[ℂ] H)
      (ESub EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDual : H →L[ℂ] H),
      IsFiniteIndexJonesTower N M tr E e 4 ∧
      IsDownwardTunnel Nsub N (M 0) tr ESub eDual 4 ∧
      IsDualCommutantBasicConstruction N (M 0) Nsub.commutant (e 0) 4 EDual eDual ∧
      (∀ x : H →L[ℂ] H, x ∈ N.commutant → x ∈ M 0 → ∃ c : ℂ, x = c • 1) ∧
      ¬ HasHigherRelCommBasis N M eDual ∧
      (∀ (C₁' : VonNeumannAlgebra H) (ED₁ : (H →L[ℂ] H) → (H →L[ℂ] H)) (e₁ : H →L[ℂ] H),
        IsDualCommutantBasicConstruction N (M 0) C₁' (e 0) 4 ED₁ e₁ →
        ¬ HasHigherRelCommBasis N M e₁) ∧
      (∀ K : ℕ, ∃ w : H →L[ℂ] H, w ∈ N.commutant ∧ w ∈ M (K + 1) ∧ w ≠ 0 ∧
        ∀ mu : H →L[ℂ] H, mu ∈ N.commutant → mu ∈ M K → EDual (w * star mu) = 0) ∧
      (∃ P : ℕ → H →L[ℂ] H, (∀ k : ℕ, IsCanonicalLevelProjection N (M k) eDual (P k)) ∧
        tr (P 0) = (1 : ℂ) / 4 ∧
        ∀ k : ℕ, 1 ≤ k → tr (P k) = 1 - ((1 : ℂ) / 2) ^ (k + 1)) := by
  sorry

/-- **Theorem 6 (Disproof of the general MathOverflow #322569 question).**
The proposition `mathoverflow_322569` is false. -/
theorem not_mathoverflow_322569 : ¬ mathoverflow_322569 := by
  sorry

/-- **Theorem 7 (Finite dihedral `D_d` sharp minimum level `k_min = d - 1` for all `d ≥ 2`).**
For every `d ≥ 2`, the finite dihedral `D_d` construction yields an irreducible index-`4` inclusion
`N ≤ M 0` of type `II_1` factors of depth `d` (with downward tunnel `Nsub` and canonical dual basic
construction `(M 0)' ≤ N' ≤ Nsub'`) such that:
1. `(M 0)' ≤ N'` admits an explicit finite right Pimsner-Popa basis in `N' ∩ M (d - 1)` (hence also
   in `N' ∩ M d` and in `⋃ k, (N' ∩ M k)`);
2. for every `k : ℕ`, `HasLevelRelCommBasis N M eDual k ↔ d - 1 ≤ k`, so `k_min = d - 1`;
3. the canonical level-`k` slice projections `P k` satisfy `tr (P 0) = 1 / 4`,
   `tr (P k) = 1 - (1 / 2) ^ (k + 1)` for `1 ≤ k < d - 1`, and `P k = 1` (so `tr (P k) = 1`) for
   all `k ≥ d - 1`. -/
theorem exists_irreducible_dihedral_sharp_level (d : ℕ) (hd : 2 ≤ d) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (Nsub N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ)
      (E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (e : ℕ → H →L[ℂ] H)
      (ESub EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDual : H →L[ℂ] H),
      IsFiniteIndexJonesTower N M tr E e 4 ∧
      IsDownwardTunnel Nsub N (M 0) tr ESub eDual 4 ∧
      IsDualCommutantBasicConstruction N (M 0) Nsub.commutant (e 0) 4 EDual eDual ∧
      (∀ x : H →L[ℂ] H, x ∈ N.commutant → x ∈ M 0 → ∃ c : ℂ, x = c • 1) ∧
      HasLevelRelCommBasis N M eDual (d - 1) ∧
      HasLevelRelCommBasis N M eDual d ∧
      HasHigherRelCommBasis N M eDual ∧
      (∀ k : ℕ, HasLevelRelCommBasis N M eDual k ↔ d - 1 ≤ k) ∧
      (∃ P : ℕ → H →L[ℂ] H, (∀ k : ℕ, IsCanonicalLevelProjection N (M k) eDual (P k)) ∧
        tr (P 0) = (1 : ℂ) / 4 ∧
        (∀ k : ℕ, 1 ≤ k → k < d - 1 → tr (P k) = 1 - ((1 : ℂ) / 2) ^ (k + 1)) ∧
        (∀ k : ℕ, d - 1 ≤ k → P k = 1 ∧ tr (P k) = 1)) := by
  sorry

/-- Sharpness of both extreme branches `k_min = d` and `k_min = d - 2` via a concrete index-`6`
`A_4 > C_2` subgroup `II_1` subfactor Jones tower on a single complex Hilbert space `H`:
1. the primal irreducible index-`6` depth-`3` (dual-depth-`4`) `II_1` subfactor `NP ≤ MP 0` admits
   an explicit finite right Pimsner-Popa basis of `(MP 0)' ≤ NP'` in `NP' ∩ MP 3` (matching the
   bonus bound `k ≤ d` at `d = 3`), admits NO finite right Pimsner-Popa basis in `NP' ∩ MP 2`
   (refuting `k ≤ d - 1` in general), satisfies `HasLevelRelCommBasis NP MP eDualP k ↔ 3 ≤ k` for
   all `k : ℕ`, and has canonical slice-projection traces `(1 / 6, 2 / 3, 8 / 9)` at `k = 0, 1, 2`
   and `1` for `k ≥ 3`;
2. its dual irreducible index-`6` depth-`4` (dual-depth-`3`) `II_1` subfactor `ND ≤ MD 0`
   (with `NP = MD 0` and `MP k = MD (k + 1)`) admits an explicit finite right Pimsner-Popa basis of
   `(MD 0)' ≤ ND'` in `ND' ∩ MD 2` (attaining `k_min = d - 2` at `d = 4`), satisfies
   `HasLevelRelCommBasis ND MD eDualD k ↔ 2 ≤ k` for all `k : ℕ`, and has canonical
   slice-projection traces `(1 / 6, 2 / 3)` at `k = 0, 1` and `1` for `k ≥ 2`;
3. concrete principal-graph systems `GP` and `GD` of index `6` verify `GP.IsPrincipalDepth 3`,
   `GP.IsDualDepth 4`, `GD.IsPrincipalDepth 4`, `GD.IsDualDepth 3`, and match every canonical
   slice-projection trace `tr (PP k)` and `tr (PD k)`. -/
theorem exists_subgroup_A4_C2_sharp_bonus_and_lower_bound :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (tr : (H →L[ℂ] H) → ℂ)
      (NsubP NP : VonNeumannAlgebra H) (MP : ℕ → VonNeumannAlgebra H)
      (EP : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (eP : ℕ → H →L[ℂ] H)
      (ESubP EDualP : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDualP : H →L[ℂ] H)
      (NsubD ND : VonNeumannAlgebra H) (MD : ℕ → VonNeumannAlgebra H)
      (ED : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (eD : ℕ → H →L[ℂ] H)
      (ESubD EDualD : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDualD : H →L[ℂ] H)
      (GP GD : PrincipalGraphSystem),
      NP = MD 0 ∧ (∀ k : ℕ, MP k = MD (k + 1)) ∧
      IsFiniteIndexJonesTower NP MP tr EP eP 6 ∧
      IsDownwardTunnel NsubP NP (MP 0) tr ESubP eDualP 6 ∧
      IsDualCommutantBasicConstruction NP (MP 0) NsubP.commutant (eP 0) 6 EDualP eDualP ∧
      (∀ x : H →L[ℂ] H, x ∈ NP.commutant → x ∈ MP 0 → ∃ c : ℂ, x = c • 1) ∧
      HasLevelRelCommBasis NP MP eDualP 3 ∧
      ¬ HasLevelRelCommBasis NP MP eDualP 2 ∧
      (∀ k : ℕ, HasLevelRelCommBasis NP MP eDualP k ↔ 3 ≤ k) ∧
      (∃ PP : ℕ → H →L[ℂ] H, (∀ k : ℕ, IsCanonicalLevelProjection NP (MP k) eDualP (PP k)) ∧
        tr (PP 0) = (1 : ℂ) / 6 ∧ tr (PP 1) = (2 : ℂ) / 3 ∧ tr (PP 2) = (8 : ℂ) / 9 ∧
        (∀ k : ℕ, 3 ≤ k → PP k = 1 ∧ tr (PP k) = 1) ∧
        (∀ k : ℕ, tr (PP k) = ((GP.levelProjectionTrace k : ℝ) : ℂ))) ∧
      IsFiniteIndexJonesTower ND MD tr ED eD 6 ∧
      IsDownwardTunnel NsubD ND (MD 0) tr ESubD eDualD 6 ∧
      IsDualCommutantBasicConstruction ND (MD 0) NsubD.commutant (eD 0) 6 EDualD eDualD ∧
      (∀ x : H →L[ℂ] H, x ∈ ND.commutant → x ∈ MD 0 → ∃ c : ℂ, x = c • 1) ∧
      HasLevelRelCommBasis ND MD eDualD 2 ∧
      ¬ HasLevelRelCommBasis ND MD eDualD 1 ∧
      (∀ k : ℕ, HasLevelRelCommBasis ND MD eDualD k ↔ 2 ≤ k) ∧
      (∃ PD : ℕ → H →L[ℂ] H, (∀ k : ℕ, IsCanonicalLevelProjection ND (MD k) eDualD (PD k)) ∧
        tr (PD 0) = (1 : ℂ) / 6 ∧ tr (PD 1) = (2 : ℂ) / 3 ∧
        (∀ k : ℕ, 2 ≤ k → PD k = 1 ∧ tr (PD k) = 1) ∧
        (∀ k : ℕ, tr (PD k) = ((GD.levelProjectionTrace k : ℝ) : ℂ))) ∧
      GP.idx = 6 ∧ GP.IsPrincipalDepth 3 ∧ GP.IsDualDepth 4 ∧
      GD.idx = 6 ∧ GD.IsPrincipalDepth 4 ∧ GD.IsDualDepth 3 := by
  sorry

end Mathoverflow322569

end
