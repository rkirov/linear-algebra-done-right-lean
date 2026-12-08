module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import LinearAlgebraDoneRightLean.Section_7B
public import LinearAlgebraDoneRightLean.Section_7C
public import LinearAlgebraDoneRightLean.Section_7D
public import Mathlib.Tactic.Linter.Style
public import CompanionHelper

/-!
# Axler, *Linear Algebra Done Right* (4e) — Section 7E: Singular Value Decomposition
-/

@[expose] public section

namespace LADR.Section_7E

open scoped InnerProductSpace RealInnerProductSpace ComplexConjugate Matrix
open Module (finrank)
open Module.End (HasEigenvalue HasEigenvector)

variable {𝕜 : Type*} [RCLike 𝕜]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]

/-! # Singular Values -/

/-! 7.64 Properties of {lit}`T* T`

For {lit}`T ∈ ℒ(V, W)`: (a) {lit}`T* T` is a positive operator on {lit}`V`;
(b) {lit}`null (T* T) = null T`; (c) {lit}`range (T* T) = range T*`;
(d) {lit}`dim range T = dim range T* = dim range (T* T)`. Axler proves this first
because the whole section rests on it — the singular values of 7.65 are defined from the
eigenvalues of {lit}`T* T`, which (a) makes nonnegative.

mathlib has all four parts ({name}`LinearMap.isPositive_adjoint_comp_self`,
{name}`LinearMap.ker_adjoint_comp_self`, {name}`LinearMap.range_adjoint_comp_self`,
{name}`LinearMap.finrank_range_adjoint`); we give Axler's proofs. -/

/-- 7.64(a) {lit}`T* T` is a positive operator on {lit}`V`, for any {lit}`T ∈ ℒ(V, W)`:
{lit}`(T* T)* = T* (T*)* = T* T`, and {lit}`⟨T* T v, v⟩ = ⟨T v, T v⟩ = ‖T v‖² ≥ 0`. -/
@[avoiding LinearMap.isPositive_adjoint_comp_self]
theorem adjComp_self_isPositive (T : V →ₗ[𝕜] W) :
    (T∗ ∘ₗ T).IsPositive := by
  constructor
  · intro x y
    simp only [LinearMap.comp_apply]
    rw [LinearMap.adjoint_inner_left, ← LinearMap.adjoint_inner_right]
  · intro x
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    rw [inner_self_eq_norm_sq_to_K]
    simp

/-- 7.64(b) {lit}`null (T* T) = null T`. Axler's proof: {lit}`T* T v = 0` gives
{lit}`‖T v‖² = ⟨T* T v, v⟩ = 0`; the other inclusion is immediate. -/
@[avoiding LinearMap.ker_adjoint_comp_self]
theorem ker_adjComp_self (T : V →ₗ[𝕜] W) :
    LinearMap.ker (T∗ ∘ₗ T) = LinearMap.ker T := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h
    have : ⟪T v, T v⟫_𝕜 = 0 := by rw [← LinearMap.adjoint_inner_right, h, inner_zero_right]
    exact inner_self_eq_zero.mp this
  · intro h; rw [h, map_zero]

/-- 7.64(c) {lit}`range (T* T) = range T*`. Axler's proof: {lit}`T* T` is self-adjoint by
(a), so {lit}`range (T* T) = (null (T* T))⟂ = (null T)⟂ = range T*` using 7.6 and (b). -/
@[avoiding LinearMap.range_adjoint_comp_self]
theorem range_adjComp_self (T : V →ₗ[𝕜] W) :
    LinearMap.range (T∗ ∘ₗ T) = LinearMap.range T∗ := by
  have hsa : (T∗ ∘ₗ T)∗ = T∗ ∘ₗ T := by
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  rw [LADR.Section_7A.range_eq_orthogonal_ker_adjoint, hsa, ker_adjComp_self,
    LADR.Section_7A.range_adjoint]

/-- 7.64(d) {lit}`dim range T = dim range T* = dim range (T* T)`. Axler's proof:
{lit}`dim range T* = dim (null T)⟂ = dim V − dim null T = dim range T` by 7.6, 6.51 and
the fundamental theorem of linear maps (3.21); the second equality is (c). -/
@[avoiding LinearMap.finrank_range_adjoint]
theorem finrank_range_adjComp_self (T : V →ₗ[𝕜] W) :
    finrank 𝕜 (LinearMap.range T) = finrank 𝕜 (LinearMap.range T∗) ∧
      finrank 𝕜 (LinearMap.range T∗) =
        finrank 𝕜 (LinearMap.range (T∗ ∘ₗ T)) := by
  refine ⟨?_, by rw [range_adjComp_self]⟩
  rw [LADR.Section_7A.range_adjoint, LADR.Section_6C.finrank_orthogonal]
  have := LADR.Section_3B.finrank_ker_add_finrank_range T
  omega

/-! 7.65 Definition: singular values

The *singular values* of {lit}`T ∈ ℒ(V, W)` are the nonnegative square roots of the
eigenvalues of {lit}`T* T`, listed in decreasing order with multiplicity.
{lit}`singularValues T : Fin (dim V) → ℝ` reads them off a decreasingly sorted orthonormal
eigenbasis {lit}`svdBasis T` of {lit}`T* T` (spectral theorem,
{name}`LADR.Section_7B.exists_orthonormalBasis_eigenvectors_antitone`); the list does not
depend on that choice ({lit}`eigenvalues_multiset_eq_of_orthonormalBases`). -/

/-- The spectral theorem for {lit}`T* T`, sorted: the data from which 7.65 reads off the
singular values. -/
theorem exists_svdBasis (T : V →ₗ[𝕜] W) :
    ∃ (e : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V) (μ : Fin (finrank 𝕜 V) → ℝ),
      Antitone μ ∧ ∀ i, (T∗ ∘ₗ T) (e i) = ((μ i : ℝ) : 𝕜) • e i :=
  LADR.Section_7B.exists_orthonormalBasis_eigenvectors_antitone _
    (adjComp_self_isPositive T).isSymmetric

/-- The orthonormal eigenbasis of {lit}`T* T` used throughout this section. -/
@[irreducible] noncomputable def svdBasis (T : V →ₗ[𝕜] W) :
    OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V :=
  (exists_svdBasis T).choose

/-- The eigenvalues of {lit}`T* T` on {lit}`svdBasis T`, in decreasing order. -/
@[irreducible] noncomputable def svdEigenvalues (T : V →ₗ[𝕜] W) : Fin (finrank 𝕜 V) → ℝ :=
  (exists_svdBasis T).choose_spec.choose

theorem svdEigenvalues_antitone (T : V →ₗ[𝕜] W) : Antitone (svdEigenvalues T) := by
  unfold svdEigenvalues
  exact (exists_svdBasis T).choose_spec.choose_spec.1

theorem adjComp_apply_svdBasis_eigenvalue (T : V →ₗ[𝕜] W) (i : Fin (finrank 𝕜 V)) :
    (T∗ ∘ₗ T) (svdBasis T i) = ((svdEigenvalues T i : ℝ) : 𝕜) • svdBasis T i := by
  unfold svdBasis svdEigenvalues
  exact (exists_svdBasis T).choose_spec.choose_spec.2 i

/-- The singular values of {lit}`T`, indexed by {lit}`svdBasis T`. -/
noncomputable def singularValues (T : V →ₗ[𝕜] W) (i : Fin (finrank 𝕜 V)) : ℝ :=
  Real.sqrt (svdEigenvalues T i)

theorem singularValues_nonneg (T : V →ₗ[𝕜] W) (i : Fin (finrank 𝕜 V)) :
    0 ≤ singularValues T i :=
  Real.sqrt_nonneg _

/-- 7.65 The singular values are listed in decreasing order, as Axler's definition
requires: the eigenvalues were sorted decreasingly and {lit}`√` preserves that. -/
theorem singularValues_antitone (T : V →ₗ[𝕜] W) : Antitone (singularValues T) :=
  fun _ _ hij => Real.sqrt_le_sqrt (svdEigenvalues_antitone T hij)

/-- The eigenvalues of the positive operator {lit}`T* T` are nonnegative (7.64(a), 7.38). -/
theorem eigenvalues_nonneg (T : V →ₗ[𝕜] W) (i : Fin (finrank 𝕜 V)) :
    0 ≤ svdEigenvalues T i := by
  have hpos := adjComp_self_isPositive T
  have hev : HasEigenvalue (T∗ ∘ₗ T) ((svdEigenvalues T i : ℝ) : 𝕜) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      (LADR.Section_7B.hasEigenvector_of_orthonormalBasis _ (adjComp_apply_svdBasis_eigenvalue T i))
  exact RCLike.ofReal_nonneg.mp (LADR.Section_7C.eigenvalue_nonneg hpos hev)

omit [FiniteDimensional 𝕜 V] in
/-- Eigenspace dimensions from *any* diagonalizing orthonormal basis: if
{lit}`S bᵢ = dᵢ bᵢ` for an orthonormal basis {lit}`b`, then {lit}`dim E(μ, S)` is the number
of indices with {lit}`dᵢ = μ`. Examples 7.66 and 7.67 diagonalize {lit}`T* T` by a basis
exhibited by hand, which is also how Axler reads the eigenvalues off. -/
theorem finrank_eigenspace_of_orthonormalBasis {m : ℕ} {S : V →ₗ[𝕜] V}
    (b : OrthonormalBasis (Fin m) 𝕜 V) (d : Fin m → 𝕜) (hb : ∀ i, S (b i) = d i • b i)
    (μ : 𝕜) :
    finrank 𝕜 (Module.End.eigenspace S μ) = Fintype.card {i // d i = μ} := by
  classical
  have hindep : LinearIndependent 𝕜 b := b.orthonormal.linearIndependent
  have hspan : Module.End.eigenspace S μ
      = Submodule.span 𝕜 (Set.range fun i : {i // d i = μ} => b i.1) := by
    apply le_antisymm
    · intro v hv
      rw [Module.End.mem_eigenspace_iff] at hv
      -- expand `v` in the basis; the coefficient at `i` vanishes unless `dᵢ = μ`
      have hrepr : ∑ i, ⟪b i, v⟫_𝕜 • b i = v := b.sum_repr' v
      have hcoeff : ∀ i, d i ≠ μ → ⟪b i, v⟫_𝕜 = 0 := by
        intro i hi
        have hzero : ∑ j, (⟪b j, v⟫_𝕜 * d j - μ * ⟪b j, v⟫_𝕜) • b j = 0 := by
          have h1 : S v = ∑ j, (⟪b j, v⟫_𝕜 * d j) • b j := by
            conv_lhs => rw [← hrepr]
            rw [map_sum]
            exact Finset.sum_congr rfl fun j _ => by
              rw [map_smul, hb j, smul_smul]
          have h2 : μ • v = ∑ j, (μ * ⟪b j, v⟫_𝕜) • b j := by
            conv_lhs => rw [← hrepr]
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
          rw [← sub_eq_zero, h1, h2, ← Finset.sum_sub_distrib] at hv
          simpa [sub_smul] using hv
        have hfac : ⟪b i, v⟫_𝕜 * (d i - μ) = 0 := by
          have h := (Fintype.linearIndependent_iff.mp hindep) _ hzero i
          linear_combination h
        rcases mul_eq_zero.mp hfac with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h) hi
      rw [← hrepr]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : d i = μ
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · rw [hcoeff i hi, zero_smul]; exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, hb i.1, i.2]
  rw [hspan]
  exact finrank_span_eq_card
    ((b.orthonormal.comp _ Subtype.val_injective).linearIndependent)

omit [FiniteDimensional 𝕜 V] in
/-- The eigenvalue list is independent of the diagonalizing basis: if {lit}`S` is diagonal
with eigenvalues {lit}`d` in one orthonormal basis and with {lit}`d'` in another, then
{lit}`d` and {lit}`d'` agree as multisets — with multiplicity, and even for bases of different
index types. Both counts are eigenspace dimensions
({name}`finrank_eigenspace_of_orthonormalBasis`). Taking one basis to be
{name}`svdBasis` identifies a hand-exhibited eigenvalue list with {name}`svdEigenvalues`,
which is how Examples 7.66 and 7.67 read the singular values off. -/
theorem eigenvalues_multiset_eq_of_orthonormalBases {m m' : ℕ} {S : V →ₗ[𝕜] V}
    (b : OrthonormalBasis (Fin m) 𝕜 V) (d : Fin m → ℝ)
    (hb : ∀ i, S (b i) = ((d i : ℝ) : 𝕜) • b i)
    (b' : OrthonormalBasis (Fin m') 𝕜 V) (d' : Fin m' → ℝ)
    (hb' : ∀ i, S (b' i) = ((d' i : ℝ) : 𝕜) • b' i) :
    Multiset.map d Finset.univ.val = Multiset.map d' Finset.univ.val := by
  classical
  refine Multiset.ext.mpr fun r => ?_
  rw [Multiset.count_map, Multiset.count_map]
  have hcount : ∀ {k : ℕ} (c : OrthonormalBasis (Fin k) 𝕜 V) (e : Fin k → ℝ),
      (∀ i, S (c i) = ((e i : ℝ) : 𝕜) • c i) →
      (Finset.univ.val.filter fun i => r = e i).card
        = finrank 𝕜 (Module.End.eigenspace S ((r : ℝ) : 𝕜)) := by
    intro k c e hc
    rw [finrank_eigenspace_of_orthonormalBasis c (fun i => ((e i : ℝ) : 𝕜)) hc ((r : ℝ) : 𝕜),
      Fintype.card_subtype, ← Finset.filter_val, Finset.card_val]
    congr 1
    refine Finset.filter_congr fun i _ => ?_
    simp [eq_comm]
  rw [hcount b d hb, hcount b' d' hb']

/-- The square of a singular value recovers the eigenvalue of {lit}`T* T`. -/
theorem singularValues_sq (T : V →ₗ[𝕜] W) (i : Fin (finrank 𝕜 V)) :
    (singularValues T i) ^ 2 = svdEigenvalues T i :=
  Real.sq_sqrt (eigenvalues_nonneg T i)

/-- The spectral theorem applied to the positive operator {lit}`T* T`: the eigenbasis
vectors satisfy {lit}`T* T eₖ = sₖ² eₖ`. Axler numbers this equation 7.72, inside the proof
of 7.70, but it is available as soon as 7.65's eigenbasis exists and 7.68/7.69 below rest on
it, so it is stated here with the rest of the 7.65 machinery. -/
theorem adjComp_apply_svdBasis (T : V →ₗ[𝕜] W) (i : Fin (finrank 𝕜 V)) :
    (T∗ ∘ₗ T) (svdBasis T i) =
      (((singularValues T i) ^ 2 : ℝ) : 𝕜) • svdBasis T i := by
  rw [singularValues_sq]
  exact adjComp_apply_svdBasis_eigenvalue T i

theorem svdBasis_ne_zero (T : V →ₗ[𝕜] W) (i : Fin (finrank 𝕜 V)) : svdBasis T i ≠ 0 := by
  intro h
  have := (svdBasis T).orthonormal.1 i
  rw [h, norm_zero] at this
  norm_num at this

/-! The key orthogonality computation, Axler's equation 7.73 in the proof of 7.70.
Writing {lit}`eₖ = svdBasis T k`,
{lit}`⟨T eⱼ, T eₖ⟩ = ⟨eⱼ, T* T eₖ⟩ = sₖ² ⟨eⱼ, eₖ⟩`, which is {lit}`sₖ²` when
{lit}`j = k` and {lit}`0` otherwise. -/
theorem inner_image_svdBasis (T : V →ₗ[𝕜] W) (j k : Fin (finrank 𝕜 V)) :
    ⟪T (svdBasis T j), T (svdBasis T k)⟫_𝕜 =
      if j = k then (((singularValues T k) ^ 2 : ℝ) : 𝕜) else 0 := by
  rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, adjComp_apply_svdBasis,
    inner_smul_left, RCLike.conj_ofReal,
    orthonormal_iff_ite.mp (svdBasis T).orthonormal j k]
  rcases eq_or_ne j k with h | h
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- {lit}`‖T eₖ‖ = sₖ`. -/
theorem norm_image_svdBasis (T : V →ₗ[𝕜] W) (i : Fin (finrank 𝕜 V)) :
    ‖T (svdBasis T i)‖ = singularValues T i := by
  have h := inner_image_svdBasis T i i
  rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h
  have h2 : (‖T (svdBasis T i)‖) ^ 2 = (singularValues T i) ^ 2 := by
    have hre := congrArg RCLike.re h
    rwa [← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.ofReal_re] at hre
  rw [← Real.sqrt_sq (norm_nonneg (T (svdBasis T i))), h2,
    Real.sqrt_sq (singularValues_nonneg T i)]

/-! 7.66 Example: singular values of an operator on {lit}`𝔽⁴`

For {lit}`T(z₁, z₂, z₃, z₄) = (0, 3z₁, 2z₂, −3z₄)` on {lit}`𝔽⁴`, Axler computes
{lit}`T* T(z₁, z₂, z₃, z₄) = (9z₁, 4z₂, 0, 9z₄)` ("as you should verify"), reads off the
eigenvalues {lit}`9, 4, 0` of {lit}`T* T` with
{lit}`dim E(9, T* T) = 2`, {lit}`dim E(4, T* T) = 1`, {lit}`dim E(0, T* T) = 1`, and
concludes that the singular values of {lit}`T` are {lit}`3, 3, 2, 0`. The point of the
example: the only eigenvalues of {lit}`T` itself are {lit}`−3` and {lit}`0`, so the
eigenvalues miss the {lit}`2` that governs {lit}`T`'s behaviour, while the singular values
see it.

We define {lit}`T` through its matrix in the standard basis, which makes {lit}`T* T` the
matrix product {lit}`Aᴴ A`. -/

/-- The matrix of the operator of Example 7.66 in the standard basis of {lit}`𝔽⁴`: its
columns are {lit}`T e₁ = (0,3,0,0)`, {lit}`T e₂ = (0,0,2,0)`, {lit}`T e₃ = 0` and
{lit}`T e₄ = (0,0,0,−3)`. -/
def A_7_66 : Matrix (Fin 4) (Fin 4) 𝕜 :=
  !![0, 0, 0, 0;
     3, 0, 0, 0;
     0, 2, 0, 0;
     0, 0, 0, -3]

/-- The operator {lit}`T(z₁, z₂, z₃, z₄) = (0, 3z₁, 2z₂, −3z₄)` of Example 7.66. -/
noncomputable def T_7_66 : EuclideanSpace 𝕜 (Fin 4) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 4) :=
  Matrix.toEuclideanLin A_7_66

/-- 7.66 {lit}`T(z₁, z₂, z₃, z₄) = (0, 3z₁, 2z₂, −3z₄)`, coordinate by coordinate. -/
theorem T_7_66_apply (z : EuclideanSpace 𝕜 (Fin 4)) :
    T_7_66 z 0 = 0 ∧ T_7_66 z 1 = 3 * z 0 ∧ T_7_66 z 2 = 2 * z 1 ∧
      T_7_66 z 3 = -3 * z 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [T_7_66, A_7_66, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_four]

/-- 7.66 The matrix form of the computation Axler leaves to the reader:
{lit}`Aᴴ A = diag(9, 4, 0, 9)`. -/
theorem conjTranspose_mul_A_7_66 :
    (A_7_66 (𝕜 := 𝕜))ᴴ * A_7_66 (𝕜 := 𝕜) = Matrix.diagonal ![9, 4, 0, 9] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A_7_66, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      Matrix.diagonal_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, map_ofNat, map_neg, map_zero, map_one]

/-- 7.66 The computation Axler leaves to the reader:
{lit}`T* T(z₁, z₂, z₃, z₄) = (9z₁, 4z₂, 0, 9z₄)`, so the standard basis diagonalizes
{lit}`T* T`. -/
theorem adjComp_T_7_66_apply (z : EuclideanSpace 𝕜 (Fin 4)) :
    (T_7_66∗ ∘ₗ T_7_66) z 0 = 9 * z 0 ∧
      (T_7_66∗ ∘ₗ T_7_66) z 1 = 4 * z 1 ∧
      (T_7_66∗ ∘ₗ T_7_66) z 2 = 0 ∧
      (T_7_66∗ ∘ₗ T_7_66) z 3 = 9 * z 3 := by
  have hadj : (T_7_66 (𝕜 := 𝕜))∗ = Matrix.toEuclideanLin (A_7_66 (𝕜 := 𝕜))ᴴ := by
    rw [T_7_66, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [LinearMap.comp_apply, hadj, T_7_66, Matrix.toLpLin_apply, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec_mulVec, conjTranspose_mul_A_7_66]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

/-- 7.66 {lit}`T* T` *is* the diagonal operator {lit}`diag(9, 4, 0, 9)`: the operator form of
{name}`conjTranspose_mul_A_7_66`, which is what lets the eigenvalues be read off. -/
theorem adjComp_T_7_66_eq :
    (T_7_66 (𝕜 := 𝕜))∗ ∘ₗ T_7_66 =
      Matrix.toEuclideanLin (Matrix.diagonal ![(9 : 𝕜), 4, 0, 9]) := by
  have hadj : (T_7_66 (𝕜 := 𝕜))∗ = Matrix.toEuclideanLin (A_7_66 (𝕜 := 𝕜))ᴴ := by
    rw [T_7_66, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hmul : ∀ M P : Matrix (Fin 4) (Fin 4) 𝕜,
      (M * P).toEuclideanLin = M.toEuclideanLin ∘ₗ P.toEuclideanLin := by
    intro M P; ext v
    simp only [LinearMap.comp_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec]
  rw [hadj, T_7_66, ← hmul, conjTranspose_mul_A_7_66]

/-- 7.66 The eigenvalues of {lit}`T* T` are exactly {lit}`9, 4, 0`, read off the diagonal
form {name}`adjComp_T_7_66_eq` via {name}`spectrum_diagonal`. -/
theorem hasEigenvalue_adjComp_T_7_66 (μ : 𝕜) :
    HasEigenvalue (T_7_66∗ ∘ₗ T_7_66) μ ↔ μ = 9 ∨ μ = 4 ∨ μ = 0 := by
  rw [adjComp_T_7_66_eq, Module.End.hasEigenvalue_iff_mem_spectrum,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.spectrum_toLin, spectrum_diagonal]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;>
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- 7.66 The eigenspace dimensions {lit}`dim E(9, T* T) = 2`, {lit}`dim E(4, T* T) = 1`,
{lit}`dim E(0, T* T) = 1`, which is what turns the eigenvalue *set* into Axler's list
{lit}`3, 3, 2, 0` with multiplicity. -/
theorem adjComp_T_7_66_apply_basisFun (i : Fin 4) :
    ((T_7_66 (𝕜 := 𝕜))∗ ∘ₗ T_7_66) (EuclideanSpace.basisFun (Fin 4) 𝕜 i)
      = ![(9 : 𝕜), 4, 0, 9] i • EuclideanSpace.basisFun (Fin 4) 𝕜 i := by
  rw [adjComp_T_7_66_eq]
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

theorem finrank_eigenspace_adjComp_T_7_66 :
    finrank 𝕜 (Module.End.eigenspace ((T_7_66 (𝕜 := 𝕜))∗ ∘ₗ T_7_66) 9) = 2 ∧
      finrank 𝕜
          (Module.End.eigenspace ((T_7_66 (𝕜 := 𝕜))∗ ∘ₗ T_7_66) 4) = 1 ∧
      finrank 𝕜
          (Module.End.eigenspace ((T_7_66 (𝕜 := 𝕜))∗ ∘ₗ T_7_66) 0) = 1 := by
  classical
  have key : ∀ μ : 𝕜,
      finrank 𝕜 (Module.End.eigenspace ((T_7_66 (𝕜 := 𝕜))∗ ∘ₗ T_7_66) μ)
        = Fintype.card {i // ![(9 : 𝕜), 4, 0, 9] i = μ} := fun μ =>
    finrank_eigenspace_of_orthonormalBasis (EuclideanSpace.basisFun (Fin 4) 𝕜) _
      adjComp_T_7_66_apply_basisFun μ
  refine ⟨?_, ?_, ?_⟩
  · rw [key, Fintype.card_subtype,
      show (Finset.univ.filter fun i => ![(9 : 𝕜), 4, 0, 9] i = 9) = {0, 3} from ?_]
    · decide
    · ext i
      fin_cases i <;>
        norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
          Matrix.vecTail]
  · rw [key, Fintype.card_subtype,
      show (Finset.univ.filter fun i => ![(9 : 𝕜), 4, 0, 9] i = 4) = {1} from ?_]
    · decide
    · ext i
      fin_cases i <;>
        norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
          Matrix.vecTail]
  · rw [key, Fintype.card_subtype,
      show (Finset.univ.filter fun i => ![(9 : 𝕜), 4, 0, 9] i = 0) = {2} from ?_]
    · decide
    · ext i
      fin_cases i <;>
        norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
          Matrix.vecTail]

/-- 7.66 The singular values of {lit}`T` are {lit}`3, 3, 2, 0` — as a multiset, i.e. with
multiplicity, which is how 7.65 lists them. ({name}`singularValues` is already Axler's
decreasing list; the multiset form avoids transporting along
{lit}`finrank 𝕜 (EuclideanSpace 𝕜 (Fin 4)) = 4`.) -/
theorem singularValues_T_7_66 :
    Multiset.map (singularValues (T_7_66 (𝕜 := 𝕜))) Finset.univ.val = {3, 3, 2, 0} := by
  classical
  set T := T_7_66 (𝕜 := 𝕜) with hT
  set S := T∗ ∘ₗ T with hS
  -- the standard basis diagonalizes `S` with eigenvalues `9, 4, 0, 9`
  have hstd : ∀ i, S (EuclideanSpace.basisFun (Fin 4) 𝕜 i)
      = ((![(9 : ℝ), 4, 0, 9] i : ℝ) : 𝕜) • EuclideanSpace.basisFun (Fin 4) 𝕜 i := by
    intro i
    rw [hS, hT, adjComp_T_7_66_apply_basisFun i]
    congr 1
    fin_cases i <;>
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        RCLike.ofReal_ofNat, RCLike.ofReal_zero]
  -- so does the Gram–Schmidt eigenbasis, with eigenvalues `sᵢ²`
  have hmul := eigenvalues_multiset_eq_of_orthonormalBases (S := S) (svdBasis T)
    (fun i => singularValues T i ^ 2) (fun i => adjComp_apply_svdBasis T i)
    (EuclideanSpace.basisFun (Fin 4) 𝕜) ![(9 : ℝ), 4, 0, 9] hstd
  -- take square roots on both sides
  have hsq := congrArg (Multiset.map Real.sqrt) hmul
  simp only [Multiset.map_map, Function.comp] at hsq
  have hcast : Multiset.map (singularValues T) Finset.univ.val
      = Multiset.map (fun i => Real.sqrt (singularValues T i ^ 2)) Finset.univ.val :=
    Multiset.map_congr rfl fun i _ => (Real.sqrt_sq (singularValues_nonneg T i)).symm
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hcast, hsq, show (Finset.univ : Finset (Fin 4)).val = {0, 1, 2, 3} from rfl]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, h9, h4]
  refine Multiset.ext.mpr fun r => ?_
  by_cases h3 : r = 3 <;> by_cases h2' : r = 2 <;> by_cases h0 : r = 0 <;>
    simp_all []

/-! 7.67 Example: singular values of a linear map from {lit}`𝔽⁴` to {lit}`𝔽³`

For the {lit}`T ∈ ℒ(𝔽⁴, 𝔽³)` with matrix {lit}`!![0,0,0,-5; 0,0,0,0; 1,1,0,0]` in the
standard bases, the matrix of {lit}`T* T` is {lit}`!![1,1,0,0; 1,1,0,0; 0,0,0,0; 0,0,0,25]`,
whose eigenvalues are {lit}`25, 2, 0` with {lit}`dim E(25, T* T) = 1`,
{lit}`dim E(2, T* T) = 1` and {lit}`dim E(0, T* T) = 2`; so the singular values of
{lit}`T` are {lit}`5, √2, 0, 0`. -/

/-! Arithmetic helpers for the {lit}`√2` in Examples 7.67 and 7.79. Everything below treats
{lit}`√2` as an element of {lit}`𝕜` satisfying {lit}`c * c = 2`, so the computations are ring
arithmetic in {lit}`𝕜` with no {lit}`ℝ → 𝕜` coercion bookkeeping. -/

theorem ofReal_sqrt_two_mul_self : ((Real.sqrt 2 : ℝ) : 𝕜) * ((Real.sqrt 2 : ℝ) : 𝕜) = 2 := by
  rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), RCLike.ofReal_ofNat]

theorem ofReal_sqrt_two_sq : ((Real.sqrt 2 : ℝ) : 𝕜) ^ 2 = 2 := by
  rw [sq]; exact ofReal_sqrt_two_mul_self

theorem ofReal_sqrt_two_ne_zero : ((Real.sqrt 2 : ℝ) : 𝕜) ≠ 0 := by
  intro h
  have h2 := ofReal_sqrt_two_mul_self (𝕜 := 𝕜)
  rw [h, mul_zero] at h2
  exact two_ne_zero h2.symm

theorem ofReal_sqrt_two_inv :
    (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜) = ((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ := RCLike.ofReal_inv _

/-- The matrix of the map of Example 7.67. -/
def A_7_67 : Matrix (Fin 3) (Fin 4) 𝕜 :=
  !![0, 0, 0, -5;
     0, 0, 0, 0;
     1, 1, 0, 0]

/-- The map {lit}`T ∈ ℒ(𝔽⁴, 𝔽³)` of Example 7.67. -/
noncomputable def T_7_67 : EuclideanSpace 𝕜 (Fin 4) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 3) :=
  Matrix.toEuclideanLin A_7_67

/-- 7.67 The matrix of {lit}`T* T` is {lit}`!![1,1,0,0; 1,1,0,0; 0,0,0,0; 0,0,0,25]`
("you can verify"). -/
theorem conjTranspose_mul_A_7_67 :
    (A_7_67 (𝕜 := 𝕜))ᴴ * A_7_67 (𝕜 := 𝕜) =
      !![1, 1, 0, 0;
         1, 1, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 25] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A_7_67, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      map_ofNat, map_neg, map_zero, map_one]

/-- 7.67 {lit}`T* T` is the operator of the matrix
{lit}`!![1,1,0,0; 1,1,0,0; 0,0,0,0; 0,0,0,25]`, the operator form of
{name}`conjTranspose_mul_A_7_67`. -/
theorem adjComp_T_7_67_eq :
    (T_7_67 (𝕜 := 𝕜))∗ ∘ₗ T_7_67 =
      Matrix.toEuclideanLin (!![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 25] :
        Matrix (Fin 4) (Fin 4) 𝕜) := by
  have hadj : (T_7_67 (𝕜 := 𝕜))∗ = Matrix.toEuclideanLin (A_7_67 (𝕜 := 𝕜))ᴴ := by
    rw [T_7_67, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hmul : ∀ (M : Matrix (Fin 4) (Fin 3) 𝕜) (P : Matrix (Fin 3) (Fin 4) 𝕜),
      (M * P).toEuclideanLin = M.toEuclideanLin ∘ₗ P.toEuclideanLin := by
    intro M P; ext v
    simp only [LinearMap.comp_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec]
  rw [hadj, T_7_67, ← hmul, conjTranspose_mul_A_7_67]

/-- The orthonormal eigenbasis of {lit}`T* T` for Example 7.67:
{lit}`(1,1,0,0)/√2` and {lit}`(1,−1,0,0)/√2` diagonalize the {lit}`(1,1;1,1)` block, with
eigenvalues {lit}`2` and {lit}`0`, while the last two standard basis vectors give {lit}`0`
and {lit}`25`. Axler exhibits the first and last of these when computing the SVD in 7.79. -/
noncomputable def u_7_67 : Fin 4 → EuclideanSpace 𝕜 (Fin 4) :=
  ![!₂[(((Real.sqrt 2)⁻¹ : ℝ) : 𝕜), (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜), 0, 0],
    !₂[(((Real.sqrt 2)⁻¹ : ℝ) : 𝕜), -(((Real.sqrt 2)⁻¹ : ℝ) : 𝕜), 0, 0],
    !₂[0, 0, 1, 0],
    !₂[0, 0, 0, 1]]

theorem orthonormal_u_7_67 : Orthonormal 𝕜 (u_7_67 (𝕜 := 𝕜)) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> rw [PiLp.inner_apply] <;>
    simp [u_7_67, RCLike.inner_apply, Fin.sum_univ_four, map_inv₀,
      RCLike.conj_ofReal, abs_of_nonneg (Real.sqrt_nonneg 2), ofReal_sqrt_two_sq] <;>
    field_simp <;> norm_num

/-- {lit}`u_7_67` is an orthonormal basis: four orthonormal vectors in a 4-dimensional
space. -/
noncomputable def basis_7_67 : OrthonormalBasis (Fin 4) 𝕜 (EuclideanSpace 𝕜 (Fin 4)) := by
  classical
  refine OrthonormalBasis.mk orthonormal_u_7_67 ?_
  have hcard : Fintype.card (Fin 4) = finrank 𝕜 (EuclideanSpace 𝕜 (Fin 4)) := by simp
  rw [← coe_basisOfOrthonormalOfCardEqFinrank orthonormal_u_7_67 hcard]
  exact (basisOfOrthonormalOfCardEqFinrank orthonormal_u_7_67 hcard).span_eq.ge

theorem basis_7_67_apply (i : Fin 4) : ⇑(basis_7_67 (𝕜 := 𝕜)) i = u_7_67 i := by
  rw [basis_7_67, OrthonormalBasis.coe_mk]

/-- The eigen-equations for {lit}`u_7_67`: {lit}`T* T uᵢ = dᵢ uᵢ` with
{lit}`d = (2, 0, 0, 25)`. -/
theorem adjComp_T_7_67_apply_basis (i : Fin 4) :
    ((T_7_67 (𝕜 := 𝕜))∗ ∘ₗ T_7_67) (⇑(basis_7_67 (𝕜 := 𝕜)) i)
      = ((![(2 : ℝ), 0, 0, 25] i : ℝ) : 𝕜) • ⇑(basis_7_67 (𝕜 := 𝕜)) i := by
  rw [adjComp_T_7_67_eq, basis_7_67_apply]
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [u_7_67, Matrix.toLpLin_apply, RCLike.ofReal_ofNat, RCLike.ofReal_zero] <;>
    field_simp <;> ring

/-- 7.67 The eigenvalues of {lit}`T* T` are {lit}`25, 2, 0`, with
{lit}`dim E(25, T* T) = 1`, {lit}`dim E(2, T* T) = 1` and {lit}`dim E(0, T* T) = 2`. -/
theorem eigenvalues_adjComp_T_7_67 :
    (∀ μ : 𝕜, HasEigenvalue (T_7_67∗ ∘ₗ T_7_67) μ ↔ μ = 25 ∨ μ = 2 ∨ μ = 0) ∧
      finrank 𝕜
          (Module.End.eigenspace ((T_7_67 (𝕜 := 𝕜))∗ ∘ₗ T_7_67) 25) = 1 ∧
      finrank 𝕜
          (Module.End.eigenspace ((T_7_67 (𝕜 := 𝕜))∗ ∘ₗ T_7_67) 2) = 1 ∧
      finrank 𝕜
          (Module.End.eigenspace ((T_7_67 (𝕜 := 𝕜))∗ ∘ₗ T_7_67) 0) = 2 := by
  classical
  have key : ∀ μ : 𝕜,
      finrank 𝕜 (Module.End.eigenspace ((T_7_67 (𝕜 := 𝕜))∗ ∘ₗ T_7_67) μ)
        = Fintype.card {i // ((![(2 : ℝ), 0, 0, 25] i : ℝ) : 𝕜) = μ} := fun μ =>
    finrank_eigenspace_of_orthonormalBasis basis_7_67 _ adjComp_T_7_67_apply_basis μ
  have hfilter : ∀ (μ : 𝕜) (t : Finset (Fin 4)),
      (Finset.univ.filter fun i => ((![(2 : ℝ), 0, 0, 25] i : ℝ) : 𝕜) = μ) = t →
      finrank 𝕜 (Module.End.eigenspace ((T_7_67 (𝕜 := 𝕜))∗ ∘ₗ T_7_67) μ)
        = t.card := by
    intro μ t ht
    rw [key, Fintype.card_subtype, ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ
    have hbot : Module.End.eigenspace ((T_7_67 (𝕜 := 𝕜))∗ ∘ₗ T_7_67) μ = ⊥
        ↔ Fintype.card {i // ((![(2 : ℝ), 0, 0, 25] i : ℝ) : 𝕜) = μ} = 0 := by
      rw [← key μ, Submodule.finrank_eq_zero]
    rw [Module.End.hasEigenvalue_iff, ne_eq, hbot, Fintype.card_eq_zero_iff,
      not_isEmpty_iff]
    constructor
    · rintro ⟨⟨i, hi⟩⟩
      fin_cases i <;>
        simp_all [RCLike.ofReal_ofNat, RCLike.ofReal_zero, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨3, by simp [RCLike.ofReal_ofNat]⟩⟩
      · exact ⟨⟨0, by simp [RCLike.ofReal_ofNat]⟩⟩
      · exact ⟨⟨1, by simp⟩⟩
  · rw [hfilter 25 {3} ?_]
    · decide
    · ext i
      fin_cases i <;>
        norm_num [RCLike.ofReal_ofNat, RCLike.ofReal_zero, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  · rw [hfilter 2 {0} ?_]
    · decide
    · ext i
      fin_cases i <;>
        norm_num [RCLike.ofReal_ofNat, RCLike.ofReal_zero, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  · rw [hfilter 0 {1, 2} ?_]
    · decide
    · ext i
      fin_cases i <;>
        norm_num [RCLike.ofReal_ofNat, RCLike.ofReal_zero, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

/-- 7.67 The singular values of {lit}`T` are {lit}`5, √2, 0, 0`, as a multiset. -/
theorem singularValues_T_7_67 :
    Multiset.map (singularValues (T_7_67 (𝕜 := 𝕜))) Finset.univ.val =
      {5, Real.sqrt 2, 0, 0} := by
  classical
  set T := T_7_67 (𝕜 := 𝕜) with hT
  have hmul := eigenvalues_multiset_eq_of_orthonormalBases
    (S := T∗ ∘ₗ T) (svdBasis T) (fun i => singularValues T i ^ 2)
    (fun i => adjComp_apply_svdBasis T i) basis_7_67 ![(2 : ℝ), 0, 0, 25]
    (by rw [hT]; exact adjComp_T_7_67_apply_basis)
  have hsq := congrArg (Multiset.map Real.sqrt) hmul
  simp only [Multiset.map_map, Function.comp] at hsq
  have hcast : Multiset.map (singularValues T) Finset.univ.val
      = Multiset.map (fun i => Real.sqrt (singularValues T i ^ 2)) Finset.univ.val :=
    Multiset.map_congr rfl fun i _ => (Real.sqrt_sq (singularValues_nonneg T i)).symm
  have h25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs5 : Real.sqrt 2 ≠ 5 := by
    intro h
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [h] at this
    norm_num at this
  rw [hcast, hsq, show (Finset.univ : Finset (Fin 4)).val = {0, 1, 2, 3} from rfl]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Real.sqrt_zero]
  refine Multiset.ext.mpr fun r => ?_
  by_cases h5 : r = 5
  · subst h5
    simp [h25, Ne.symm hs5,
      (by norm_num : (5 : ℝ) ≠ 0)]
  · by_cases hsr : r = Real.sqrt 2
    · subst hsr
      simp [h25, hs5, hs0]
    · by_cases h0 : r = 0
      · subst h0
        simp [h25, Ne.symm hs0, (by norm_num : (0 : ℝ) ≠ 5)]
      · simp [h25, h5, hsr, h0]

/-! # Role of Positive Singular Values -/

/-- The pointwise reading of 7.64(b) ({name}`ker_adjComp_self`): {lit}`T* T v = 0 ⟺ T v = 0`.
Convenient in the arguments below. -/
theorem adjComp_eq_zero_iff (T : V →ₗ[𝕜] W) (v : V) :
    (T∗ ∘ₗ T) v = 0 ↔ T v = 0 := by
  rw [← LinearMap.mem_ker, ← LinearMap.mem_ker, ker_adjComp_self]

/-- If all singular values are nonzero then {lit}`T* T` is injective. -/
theorem adjComp_injective (T : V →ₗ[𝕜] W) (hs : ∀ i, singularValues T i ≠ 0) :
    Function.Injective (T∗ ∘ₗ T) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hzero : ∀ i, ⟪svdBasis T i, v⟫_𝕜 = 0 := by
    intro i
    have hsym := (adjComp_self_isPositive T).isSymmetric
    have h1 : ⟪svdBasis T i, (T∗ ∘ₗ T) v⟫_𝕜
        = (((singularValues T i) ^ 2 : ℝ) : 𝕜) * ⟪svdBasis T i, v⟫_𝕜 := by
      rw [← hsym (svdBasis T i) v, adjComp_apply_svdBasis, inner_smul_left, RCLike.conj_ofReal]
    rw [hv, inner_zero_right] at h1
    have hs2 : (((singularValues T i) ^ 2 : ℝ) : 𝕜) ≠ 0 := by
      have : (singularValues T i) ^ 2 ≠ 0 := pow_ne_zero 2 (hs i)
      exact_mod_cast this
    rcases mul_eq_zero.mp h1.symm with hc | hc
    · exact absurd hc hs2
    · exact hc
  have : v = ∑ i, ⟪svdBasis T i, v⟫_𝕜 • svdBasis T i := ((svdBasis T).sum_repr' v).symm
  rw [this]
  apply Finset.sum_eq_zero
  intro i _
  rw [hzero i, zero_smul]

/-- 7.68(a) {lit}`T` is injective {lit}`⟺` {lit}`0` is not a singular value of
{lit}`T`. -/
theorem injective_iff_singularValues_ne_zero (T : V →ₗ[𝕜] W) :
    Function.Injective T ↔ ∀ i, singularValues T i ≠ 0 := by
  constructor
  · intro hinj i hzero
    have hz : (((singularValues T i) ^ 2 : ℝ) : 𝕜) = 0 := by rw [hzero]; norm_num
    have hzero2 : (T∗ ∘ₗ T) (svdBasis T i) = 0 := by
      rw [adjComp_apply_svdBasis, hz, zero_smul]
    have hTe : T (svdBasis T i) = 0 := (adjComp_eq_zero_iff T _).mp hzero2
    have hv0 : svdBasis T i = 0 := hinj (by rw [hTe, map_zero])
    exact svdBasis_ne_zero T i hv0
  · intro hs a b hab
    have h0 : T (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h1 : (T∗ ∘ₗ T) (a - b) = 0 := (adjComp_eq_zero_iff T _).mpr h0
    have h2 : a - b = 0 := adjComp_injective T hs (by rw [h1, map_zero])
    exact sub_eq_zero.mp h2

/-! 7.68 Role of positive singular values, parts (b) and (c)

(b) the number of positive singular values of {lit}`T` equals {lit}`dim range T`;
(c) {lit}`T` is surjective {lit}`⟺` the number of positive singular values equals
{lit}`dim W`.

Part (a) is proved above. For (b) Axler argues through {lit}`T* T` rather than through
the SVD (which comes later): the spectral theorem makes
{lit}`dim range (T* T)` the number of positive eigenvalues of {lit}`T* T`, and 7.64(d)
transports that to {lit}`dim range T`. (c) then follows from (b). -/

/-- 7.68(b) The number of positive singular values of {lit}`T` equals
{lit}`dim range T`. The eigenbasis vectors {lit}`eₖ` with {lit}`sₖ ≠ 0` span
{lit}`range (T* T)` — each is {lit}`(sₖ²)⁻¹ • T* T eₖ`, and conversely {lit}`T* T v`
expands over them by 7.72 — and they are orthonormal, so
{lit}`dim range (T* T)` is their number; 7.64(d) then replaces
{lit}`range (T* T)` by {lit}`range T`. -/
theorem card_pos_singularValues_eq_finrank_range (T : V →ₗ[𝕜] W) :
    Fintype.card {i : Fin (finrank 𝕜 V) // singularValues T i ≠ 0}
      = finrank 𝕜 (LinearMap.range T) := by
  have hindep : LinearIndependent 𝕜
      (fun i : {i : Fin (finrank 𝕜 V) // singularValues T i ≠ 0} => svdBasis T i.1) :=
    ((svdBasis T).orthonormal.comp _ Subtype.val_injective).linearIndependent
  have hsq : ∀ i : Fin (finrank 𝕜 V), singularValues T i ≠ 0 →
      (((singularValues T i) ^ 2 : ℝ) : 𝕜) ≠ 0 := by
    intro i hi
    have : (singularValues T i) ^ 2 ≠ 0 := pow_ne_zero 2 hi
    exact_mod_cast this
  have hspan : Submodule.span 𝕜
      (Set.range fun i : {i : Fin (finrank 𝕜 V) // singularValues T i ≠ 0} => svdBasis T i.1)
      = LinearMap.range (T∗ ∘ₗ T) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨(((singularValues T i.1) ^ 2 : ℝ) : 𝕜)⁻¹ • svdBasis T i.1, by
        rw [map_smul, adjComp_apply_svdBasis, smul_smul, inv_mul_cancel₀ (hsq i.1 i.2), one_smul]⟩
    · rintro _ ⟨v, rfl⟩
      have hv : (T∗ ∘ₗ T) v
          = ∑ i, ⟪svdBasis T i, v⟫_𝕜 • (((singularValues T i) ^ 2 : ℝ) : 𝕜) • svdBasis T i := by
        conv_lhs => rw [← (svdBasis T).sum_repr' v]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, adjComp_apply_svdBasis]
      rw [hv]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : singularValues T i = 0
      · rw [hi]; simp
      · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩))
  rw [(finrank_range_adjComp_self T).1.trans (finrank_range_adjComp_self T).2, ← hspan]
  exact (finrank_span_eq_card hindep).symm

/-- 7.68(c) {lit}`T` is surjective iff the number of positive singular values of
{lit}`T` equals {lit}`dim W`. -/
theorem surjective_iff_card_pos_singularValues (T : V →ₗ[𝕜] W) :
    Function.Surjective T ↔
      Fintype.card {i : Fin (finrank 𝕜 V) // singularValues T i ≠ 0} = finrank 𝕜 W := by
  rw [card_pos_singularValues_eq_finrank_range, ← LinearMap.range_eq_top]
  constructor
  · intro h; rw [h]; exact finrank_top 𝕜 W
  · intro h; exact Submodule.eq_top_of_finrank_eq h

/-- The positive singular values come first: {lit}`sᵢ ≠ 0 ⟺ i < dim range T` (0-indexed),
since the list is decreasing with {lit}`dim range T` positive entries (7.68(b)). -/
theorem singularValues_ne_zero_iff (T : V →ₗ[𝕜] W) (i : Fin (finrank 𝕜 V)) :
    singularValues T i ≠ 0 ↔ (i : ℕ) < finrank 𝕜 (LinearMap.range T) := by
  classical
  have hcard : (Finset.univ.filter fun j => singularValues T j ≠ 0).card
      = finrank 𝕜 (LinearMap.range T) := by
    rw [← card_pos_singularValues_eq_finrank_range, Fintype.card_subtype]
  have hanti := singularValues_antitone T
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter fun j => singularValues T j ≠ 0 := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (lt_of_lt_of_le (lt_of_le_of_ne (singularValues_nonneg T i) (Ne.symm hi))
        (hanti hj)).ne'
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic, hcard] at this
    omega
  · intro hi h0
    have hsub : (Finset.univ.filter fun j => singularValues T j ≠ 0) ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hij
      exact hj (le_antisymm ((hanti (not_lt.mp hij)).trans h0.le) (singularValues_nonneg T j))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio, hcard] at this
    omega

/-- Axler's list {lit}`s₁, …, sₘ` of positive singular values, 0-indexed: {lit}`Fin m` with
{lit}`m = dim range T`, sitting as the first {lit}`m` indices. -/
noncomputable def svdIndexEquiv (T : V →ₗ[𝕜] W) :
    Fin (finrank 𝕜 (LinearMap.range T)) ≃ {i : Fin (finrank 𝕜 V) // singularValues T i ≠ 0} where
  toFun k := ⟨Fin.castLE (LinearMap.finrank_range_le T) k,
    (singularValues_ne_zero_iff T _).mpr k.2⟩
  invFun i := ⟨i.1, (singularValues_ne_zero_iff T i.1).mp i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! 7.69 Isometries characterized by having all singular values equal 1

{lit}`S ∈ ℒ(V, W)` is an isometry {lit}`⟺` all singular values of {lit}`S` equal
{lit}`1`, because {lit}`S` is an isometry {lit}`⟺ S* S = I` (7.49) {lit}`⟺` all
eigenvalues of {lit}`S* S` equal {lit}`1` (spectral theorem). -/
theorem isometry_iff_singularValues_eq_one (S : V →ₗ[𝕜] W) :
    Isometry S ↔ ∀ i, singularValues S i = 1 := by
  rw [LADR.Section_7D.isometry_iff_adjoint_comp]
  constructor
  · intro hS i
    have hself : ⟪svdBasis S i, svdBasis S i⟫_𝕜 = 1 := by
      rw [orthonormal_iff_ite.mp (svdBasis S).orthonormal i i, ite_eq_left rfl]
    have h1 : (((singularValues S i) ^ 2 : ℝ) : 𝕜) * ⟪svdBasis S i, svdBasis S i⟫_𝕜
        = ⟪svdBasis S i, svdBasis S i⟫_𝕜 := by
      rw [← inner_smul_right, ← adjComp_apply_svdBasis, hS, Module.End.one_apply]
    rw [hself, mul_one] at h1
    have hr : (singularValues S i) ^ 2 = 1 := by exact_mod_cast h1
    have : singularValues S i = Real.sqrt ((singularValues S i) ^ 2) :=
      (Real.sqrt_sq (singularValues_nonneg S i)).symm
    rw [this, hr, Real.sqrt_one]
  · intro hS
    apply (svdBasis S).toBasis.ext
    intro i
    rw [OrthonormalBasis.coe_toBasis, Module.End.one_apply, adjComp_apply_svdBasis, hS i]
    norm_num

/-! # Singular Value Decomposition -/

/-- The normalized image vectors {lit}`fₖ = T eₖ / sₖ` (set to {lit}`0` when
{lit}`sₖ = 0`), as in 7.73. -/
noncomputable def svdImage (T : V →ₗ[𝕜] W) (i : Fin (finrank 𝕜 V)) : W :=
  if singularValues T i = 0 then 0 else (singularValues T i : 𝕜)⁻¹ • T (svdBasis T i)

/-- {lit}`T eₖ = sₖ fₖ` for every {lit}`k` (including {lit}`sₖ = 0`, where both
sides vanish because {lit}`T eₖ = 0`). -/
theorem svdBasis_image_eq (T : V →ₗ[𝕜] W) (i : Fin (finrank 𝕜 V)) :
    T (svdBasis T i) = (singularValues T i : 𝕜) • svdImage T i := by
  rw [svdImage]
  by_cases h : singularValues T i = 0
  · rw [ite_eq_left h, smul_zero]
    have : ‖T (svdBasis T i)‖ = 0 := by rw [norm_image_svdBasis, h]
    exact norm_eq_zero.mp this
  · rw [ite_eq_right h, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast h : (singularValues T i : 𝕜) ≠ 0), one_smul]

/-- The indices {lit}`k` with {lit}`sₖ ≠ 0` (in order, {name}`svdIndexEquiv`). -/
abbrev svdIndex (T : V →ₗ[𝕜] W) := {i : Fin (finrank 𝕜 V) // singularValues T i ≠ 0}

/-- 7.73 The vectors {lit}`fₖ = svdImage T k` with {lit}`sₖ ≠ 0` form an
orthonormal list in {lit}`W`. -/
theorem svdImage_orthonormal (T : V →ₗ[𝕜] W) :
    Orthonormal 𝕜 (fun i : svdIndex T => svdImage T i.1) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  simp only [svdImage, ite_eq_right hi, ite_eq_right hj]
  rw [inner_smul_left, inner_smul_right, inner_image_svdBasis, map_inv₀, RCLike.conj_ofReal]
  rcases eq_or_ne i j with h | h
  · subst h
    rw [ite_eq_left rfl, ite_eq_left (by rfl : (⟨i, hi⟩ : svdIndex T) = ⟨i, hj⟩),
      RCLike.ofReal_pow]
    have hne : (singularValues T i : 𝕜) ≠ 0 := by exact_mod_cast hi
    field_simp
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (Subtype.ext_iff.mp hh)), mul_zero, mul_zero]

/-- 7.71 The singular value decomposition formula, summed over the whole basis
{lit}`svdBasis T` (the terms with {lit}`sₖ = 0` vanish). Axler's {lit}`⟨v, eₖ⟩` is
mathlib's {lit}`⟪eₖ, v⟫`. -/
theorem svd_apply (T : V →ₗ[𝕜] W) (v : V) :
    T v = ∑ i, (singularValues T i : 𝕜) • ⟪svdBasis T i, v⟫_𝕜 • svdImage T i := by
  conv_lhs => rw [← (svdBasis T).sum_repr' v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, svdBasis_image_eq]
  exact smul_comm _ _ _

/-- A *singular value decomposition* of {lit}`T` in Axler's sense (7.70, 7.76, 7E.8):
positive numbers {lit}`s₁, …, sₘ`, orthonormal lists {lit}`e₁, …, eₘ` in {lit}`V` and
{lit}`f₁, …, fₘ` in {lit}`W`, with {lit}`T v = s₁⟨v, e₁⟩f₁ + ⋯ + sₘ⟨v, eₘ⟩fₘ`. -/
structure IsSVD {ι : Type*} [Fintype ι] (T : V →ₗ[𝕜] W) (s : ι → ℝ) (e : ι → V) (f : ι → W) :
    Prop where
  pos : ∀ k, 0 < s k
  orthonormal_left : Orthonormal 𝕜 e
  orthonormal_right : Orthonormal 𝕜 f
  apply_eq : ∀ v, T v = ∑ k, (s k : 𝕜) • ⟪e k, v⟫_𝕜 • f k

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
/-- In a singular value decomposition, {lit}`T eₖ = sₖ fₖ`. -/
theorem IsSVD.apply_left {ι : Type*} [Fintype ι] {T : V →ₗ[𝕜] W} {s : ι → ℝ} {e : ι → V}
    {f : ι → W} (h : IsSVD T s e f) (j : ι) : T (e j) = (s j : 𝕜) • f j := by
  classical
  rw [h.apply_eq, Finset.sum_eq_single j
      (fun k _ hkj => by rw [h.orthonormal_left.2 hkj, zero_smul, smul_zero])
      (fun hj => absurd (Finset.mem_univ j) hj),
    orthonormal_iff_ite.mp h.orthonormal_left j j, ite_eq_left rfl, one_smul]

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
/-- Reindexing a singular value decomposition. -/
theorem IsSVD.reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] {T : V →ₗ[𝕜] W} {s : ι → ℝ}
    {e : ι → V} {f : ι → W} (h : IsSVD T s e f) (σ : ι' ≃ ι) :
    IsSVD T (s ∘ σ) (e ∘ σ) (f ∘ σ) where
  pos k := h.pos (σ k)
  orthonormal_left := h.orthonormal_left.comp σ σ.injective
  orthonormal_right := h.orthonormal_right.comp σ σ.injective
  apply_eq v := by
    rw [h.apply_eq v]
    exact (σ.sum_comp (fun k => (s k : 𝕜) • ⟪e k, v⟫_𝕜 • f k)).symm

/-- The constructed lists over the indices with {lit}`sₖ ≠ 0` form an SVD. -/
theorem isSVD_svdIndex (T : V →ₗ[𝕜] W) :
    IsSVD T (fun i : svdIndex T => singularValues T i) (fun i => svdBasis T i)
      (fun i => svdImage T i) where
  pos i := lt_of_le_of_ne (singularValues_nonneg T i) (Ne.symm i.2)
  orthonormal_left := (svdBasis T).orthonormal.comp _ Subtype.val_injective
  orthonormal_right := svdImage_orthonormal T
  apply_eq v := by
    classical
    rw [svd_apply T v, ← Finset.sum_subtype (Finset.univ.filter fun i => singularValues T i ≠ 0)
      (fun i => by simp) (fun i => (singularValues T i : 𝕜) • ⟪svdBasis T i, v⟫_𝕜 • svdImage T i)]
    refine (Finset.sum_filter_of_ne (p := fun i => singularValues T i ≠ 0)
      fun i _ h0 hi => h0 ?_).symm
    rw [hi, RCLike.ofReal_zero, zero_smul]

/-- 7.70 for the constructed lists: with {lit}`m = dim range T`, the first {lit}`m` singular
values with {lit}`eₖ = svdBasis T k` and {lit}`fₖ = svdImage T k` form an SVD. -/
theorem isSVD_svd (T : V →ₗ[𝕜] W) :
    IsSVD T (fun k : Fin (finrank 𝕜 (LinearMap.range T)) =>
        singularValues T (Fin.castLE (LinearMap.finrank_range_le T) k))
      (fun k => svdBasis T (Fin.castLE (LinearMap.finrank_range_le T) k))
      (fun k => svdImage T (Fin.castLE (LinearMap.finrank_range_le T) k)) :=
  (isSVD_svdIndex T).reindex (svdIndexEquiv T)

/-- 7.70 Singular value decomposition: if the positive singular values of {lit}`T` are
{lit}`s₁, …, sₘ` (so {lit}`m = dim range T`, 7.68(b)), there are orthonormal lists
{lit}`e₁, …, eₘ` in {lit}`V` and {lit}`f₁, …, fₘ` in {lit}`W` with
{lit}`T v = s₁⟨v, e₁⟩f₁ + ⋯ + sₘ⟨v, eₘ⟩fₘ` (7.71). The lists constructed in the proof are
{name}`isSVD_svd`. -/
theorem singularValueDecomposition (T : V →ₗ[𝕜] W) :
    ∃ (e : Fin (finrank 𝕜 (LinearMap.range T)) → V) (f : Fin (finrank 𝕜 (LinearMap.range T)) → W),
      IsSVD T (fun k => singularValues T (Fin.castLE (LinearMap.finrank_range_le T) k)) e f :=
  ⟨_, _, isSVD_svd T⟩

/-! # Diagonal Matrices and the Adjoint -/

/-! 7.74 Definition: diagonal matrix

An {lit}`M`-by-{lit}`N` matrix is *diagonal* if every entry off the main diagonal
is {lit}`0` (mathlib's {lit}`Matrix.IsDiag` requires a square matrix; this is the
rectangular generalization). -/

def IsRectDiagonal {p n : ℕ} (A : Matrix (Fin p) (Fin n) 𝕜) : Prop :=
  ∀ (j : Fin p) (k : Fin n), (j : ℕ) ≠ (k : ℕ) → A j k = 0

/-! 7.75 Singular value decomposition of the adjoint and pseudoinverse

If {lit}`T v = s₁⟨v, e₁⟩f₁ + ⋯ + sₘ⟨v, eₘ⟩fₘ` is a singular value decomposition (7.76),
then {lit}`T* w = s₁⟨w, f₁⟩e₁ + ⋯ + sₘ⟨w, fₘ⟩eₘ` (7.77) and
{lit}`T† w = (⟨w, f₁⟩/s₁)e₁ + ⋯ + (⟨w, fₘ⟩/sₘ)eₘ` (7.78). Axler also assumes the
{lit}`sₖ` are the positive singular values of {lit}`T`; the proof does not use this
(and 7E.8(c) shows it follows). -/

/-- 7.77: {lit}`⟨T v, w⟩ = ∑ sₖ ⟨v, eₖ⟩ ⟨fₖ, w⟩ = ⟨v, ∑ sₖ ⟨w, fₖ⟩ eₖ⟩`. -/
theorem IsSVD.adjoint_apply {ι : Type*} [Fintype ι] {T : V →ₗ[𝕜] W} {s : ι → ℝ}
    {e : ι → V} {f : ι → W} (h : IsSVD T s e f) (w : W) :
    T∗ w = ∑ k, (s k : 𝕜) • ⟪f k, w⟫_𝕜 • e k := by
  refine ext_inner_left 𝕜 fun v => ?_
  rw [LinearMap.adjoint_inner_right, inner_sum, h.apply_eq v, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    RCLike.conj_ofReal, inner_conj_symm]
  ring

omit [FiniteDimensional 𝕜 W] in
/-- 7.78. Axler's proof: for {lit}`v = ∑ (⟨w, fₖ⟩/sₖ) eₖ`, {lit}`T v = ∑ ⟨w, fₖ⟩ fₖ`, which
is {lit}`P_(range T) w` because {lit}`f₁, …, fₘ` is an orthonormal basis of {lit}`range T`
(6.57(i)); and {lit}`v ∈ (null T)⟂`, so {lit}`v = T† w` (6.68). -/
theorem IsSVD.pinv_apply {ι : Type*} [Fintype ι] {T : V →ₗ[𝕜] W} {s : ι → ℝ}
    {e : ι → V} {f : ι → W} (h : IsSVD T s e f) (w : W) :
    T† w = ∑ k, (s k : 𝕜)⁻¹ • ⟪f k, w⟫_𝕜 • e k := by
  have hs := h.pos
  have hf := h.orthonormal_right
  have hT := h.apply_eq
  have hTe := h.apply_left
  classical
  have hs0 : ∀ k, (s k : 𝕜) ≠ 0 := fun k => RCLike.ofReal_ne_zero.mpr (hs k).ne'
  -- ⟨fⱼ, ∑ cₖ fₖ⟩ = cⱼ
  have hfsum : ∀ (c : ι → 𝕜) j, ⟪f j, ∑ k, c k • f k⟫_𝕜 = c j := fun c j =>
    hf.inner_right_fintype c j
  set v := ∑ k, (s k : 𝕜)⁻¹ • ⟪f k, w⟫_𝕜 • e k with hv
  set u := ∑ k, ⟪f k, w⟫_𝕜 • f k with hu
  have hTv : T v = u := by
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, hTe, smul_smul, smul_smul]
    congr 1
    have := hs0 k
    field_simp
  -- range T = span(f₁, …, fₘ)
  have hrange : LinearMap.range T = Submodule.span 𝕜 (Set.range f) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hT x]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact ⟨(s k : 𝕜)⁻¹ • e k, by rw [map_smul, hTe, smul_smul, inv_mul_cancel₀ (hs0 k),
        one_smul]⟩
  -- 6.57(i): P_(range T) w = ∑ ⟨w, fₖ⟩ fₖ
  have hP : (LinearMap.range T).starProjection w = u := by
    refine LADR.Section_6C.starProjection_eq_of_mem _ ?_ ?_
    · rw [hrange, hu]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨k, rfl⟩)
    · rw [hrange, Submodule.mem_orthogonal]
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        rw [inner_sub_right, hu, hfsum, sub_self]
      | zero => rw [inner_zero_left]
      | add _ _ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
      | smul c _ _ h => rw [inner_smul_left, h, mul_zero]
  -- v ∈ (null T)⟂: each eₖ is orthogonal to null T
  have hperp : ∀ x ∈ LinearMap.ker T, ∀ k, ⟪e k, x⟫_𝕜 = 0 := by
    intro x hx k
    have h0 := congrArg (fun y => ⟪f k, y⟫_𝕜) (hT x)
    simp only [LinearMap.mem_ker.mp hx, inner_zero_right] at h0
    rw [show (fun k => (s k : 𝕜) • ⟪e k, x⟫_𝕜 • f k) = fun k => ((s k : 𝕜) * ⟪e k, x⟫_𝕜) • f k
      from funext fun k => smul_smul _ _ _, hfsum] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (hs0 k)
  have hvmem : v ∈ (LinearMap.ker T)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    rw [hv, inner_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [inner_smul_right, inner_smul_right, inner_eq_zero_symm.mp (hperp x hx k), mul_zero,
      mul_zero]
  exact LADR.Section_6C.pinv_eq_of T hvmem (by rw [hTv, hP])

/-- 7.77 for the singular value decomposition constructed in 7.70. -/
theorem adjoint_svd_apply (T : V →ₗ[𝕜] W) (w : W) :
    T∗ w = ∑ k : Fin (finrank 𝕜 (LinearMap.range T)),
      (singularValues T (Fin.castLE (LinearMap.finrank_range_le T) k) : 𝕜) •
        ⟪svdImage T (Fin.castLE (LinearMap.finrank_range_le T) k), w⟫_𝕜 •
          svdBasis T (Fin.castLE (LinearMap.finrank_range_le T) k) :=
  (isSVD_svd T).adjoint_apply w

/-- 7.78 for the singular value decomposition constructed in 7.70. -/
theorem pinv_svd_apply (T : V →ₗ[𝕜] W) (w : W) :
    T† w = ∑ k : Fin (finrank 𝕜 (LinearMap.range T)),
      (singularValues T (Fin.castLE (LinearMap.finrank_range_le T) k) : 𝕜)⁻¹ •
        ⟪svdImage T (Fin.castLE (LinearMap.finrank_range_le T) k), w⟫_𝕜 •
          svdBasis T (Fin.castLE (LinearMap.finrank_range_le T) k) :=
  (isSVD_svd T).pinv_apply w


/-! 7.79 Example: finding a singular value decomposition

For the {lit}`T ∈ ℒ(𝔽⁴, 𝔽³)` of Example 7.67, {lit}`T(x₁,x₂,x₃,x₄) = (−5x₄, 0, x₁+x₂)`,
the positive eigenvalues of {lit}`T* T` are {lit}`25, 2` (each of multiplicity one), so the
positive singular values are {lit}`5, √2`. Orthonormal bases of the two eigenspaces are
{lit}`(0,0,0,1)` and {lit}`(1/√2, 1/√2, 0, 0)`, so following the proof of 7.70 Axler takes
{lit}`e₁ = (0,0,0,1)`, {lit}`e₂ = (1/√2, 1/√2, 0, 0)` and
{lit}`f₁ = T e₁ / 5 = (−1,0,0)`, {lit}`f₂ = T e₂ / √2 = (0,0,1)`, giving
{lit}`T v = 5⟨v, e₁⟩ f₁ + √2⟨v, e₂⟩ f₂`. -/

/-- {lit}`e₁ = (0,0,0,1)`, {lit}`e₂ = (1/√2, 1/√2, 0, 0)`: the orthonormal list in
{lit}`𝔽⁴` of Example 7.79. -/
noncomputable def e_7_79 : Fin 2 → EuclideanSpace 𝕜 (Fin 4) :=
  ![!₂[0, 0, 0, 1], !₂[(((Real.sqrt 2)⁻¹ : ℝ) : 𝕜), (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜), 0, 0]]

/-- {lit}`f₁ = T e₁ / 5 = (−1,0,0)`, {lit}`f₂ = T e₂ / √2 = (0,0,1)`: the orthonormal list
in {lit}`𝔽³` of Example 7.79. -/
def f_7_79 : Fin 2 → EuclideanSpace 𝕜 (Fin 3) :=
  ![!₂[-1, 0, 0], !₂[0, 0, 1]]

/-- 7.79 {lit}`T(x₁,x₂,x₃,x₄) = (−5x₄, 0, x₁+x₂)`, coordinate by coordinate. -/
theorem T_7_67_apply (v : EuclideanSpace 𝕜 (Fin 4)) :
    T_7_67 v 0 = -5 * v 3 ∧ T_7_67 v 1 = 0 ∧ T_7_67 v 2 = v 0 + v 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [T_7_67, A_7_67, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_four]

/-- 7.79 Axler's lists are a singular value decomposition of {lit}`T`:
{lit}`T v = 5⟨v, e₁⟩f₁ + √2⟨v, e₂⟩f₂`. -/
theorem svd_7_79 :
    IsSVD (T_7_67 (𝕜 := 𝕜)) ![5, Real.sqrt 2] e_7_79 f_7_79 := by
  suffices h : Orthonormal 𝕜 (e_7_79 (𝕜 := 𝕜)) ∧ Orthonormal 𝕜 (f_7_79 (𝕜 := 𝕜)) ∧
      ∀ v : EuclideanSpace 𝕜 (Fin 4), T_7_67 v =
        (5 : 𝕜) • ⟪e_7_79 0, v⟫_𝕜 • f_7_79 0 +
          (((Real.sqrt 2 : ℝ) : 𝕜)) • ⟪e_7_79 1, v⟫_𝕜 • f_7_79 1 by
    refine ⟨fun k => ?_, h.1, h.2.1, fun v => ?_⟩
    · fin_cases k <;> simp
    · rw [h.2.2 v, Fin.sum_univ_two]
      congr 2
      exact (RCLike.ofReal_ofNat 5).symm
  -- Treat `√2` as an element of `𝕜` with `c * c = 2`; then everything below is ring
  -- arithmetic in `𝕜` and no `ℝ → 𝕜` coercion lemma is needed.
  have hc2 : ((Real.sqrt 2 : ℝ) : 𝕜) * ((Real.sqrt 2 : ℝ) : 𝕜) = 2 := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      RCLike.ofReal_ofNat]
  have hcne : ((Real.sqrt 2 : ℝ) : 𝕜) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hc2
    exact two_ne_zero hc2.symm
  have hinv : (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜) = ((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ := RCLike.ofReal_inv _
  have hcsq : ((Real.sqrt 2 : ℝ) : 𝕜) ^ 2 = 2 := by rw [sq]; exact hc2
  refine ⟨?_, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      (rw [PiLp.inner_apply]
       simp [e_7_79, RCLike.inner_apply, Fin.sum_univ_four, hinv, map_inv₀,
         RCLike.conj_ofReal, abs_of_nonneg (Real.sqrt_nonneg 2), hcsq]
       try field_simp
       try norm_num)
  · rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> rw [PiLp.inner_apply] <;>
      simp [f_7_79, RCLike.inner_apply, Fin.sum_univ_three]
  · intro v
    obtain ⟨hT0, hT1, hT2⟩ := T_7_67_apply (𝕜 := 𝕜) v
    have he0 : ⟪e_7_79 (𝕜 := 𝕜) 0, v⟫_𝕜 = v 3 := by
      rw [PiLp.inner_apply]
      simp [e_7_79, RCLike.inner_apply, Fin.sum_univ_four]
    have he1 : ⟪e_7_79 (𝕜 := 𝕜) 1, v⟫_𝕜
        = ((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ * v 0 + ((Real.sqrt 2 : ℝ) : 𝕜)⁻¹ * v 1 := by
      rw [PiLp.inner_apply]
      simp [e_7_79, RCLike.inner_apply, Fin.sum_univ_four, hinv, map_inv₀,
        RCLike.conj_ofReal, mul_comm]
    ext k
    fin_cases k <;>
      simp [hT0, hT1, hT2, he0, he1, f_7_79, RCLike.real_smul_eq_coe_mul]

/-- Axler's index set {lit}`1, …, m` in 7.80: the indices carrying a *positive* singular
value of {lit}`A`. Its cardinality is {lit}`A.rank`
({lit}`rank_eq_card_posSingularIdx`), so using it as the middle index of the
factorization is Axler's "rank {lit}`m`" without a numeral and an equation to carry
around. -/
abbrev posSingularIdx {p n : ℕ} (A : Matrix (Fin p) (Fin n) 𝕜) :=
  svdIndex (Matrix.toEuclideanLin A)

/-- The number of positive singular values of {lit}`A` is the rank of {lit}`A`: 7.68(b)
({name}`card_pos_singularValues_eq_finrank_range`) transported from
{lit}`dim range (toEuclideanLin A)` to {name}`Matrix.rank` along
{name}`Matrix.rank_eq_finrank_range_toLin`. -/
theorem rank_eq_card_posSingularIdx {p n : ℕ} (A : Matrix (Fin p) (Fin n) 𝕜) :
    A.rank = Fintype.card (posSingularIdx A) := by
  rw [Matrix.rank_eq_finrank_range_toLin A (EuclideanSpace.basisFun (Fin p) 𝕜).toBasis
      (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis,
    ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact (card_pos_singularValues_eq_finrank_range _).symm

/-- The operator {lit}`x ↦ A x` on coordinates. -/
theorem ofLp_toEuclideanLin_apply {p n : ℕ} (A : Matrix (Fin p) (Fin n) 𝕜) (x : EuclideanSpace 𝕜 (Fin n)) :
    WithLp.ofLp (Matrix.toEuclideanLin A x) = A *ᵥ WithLp.ofLp x := by
  simp [Matrix.toLpLin_apply]

/-- First step of Axler's proof of 7.80: {lit}`A C = B D`, checked column by column
({lit}`A eₖ = T eₖ = sₖ fₖ`). -/
theorem matrix_svd_AC {p n : ℕ} (A : Matrix (Fin p) (Fin n) 𝕜) :
    A * (Matrix.of fun k (i : posSingularIdx A) => svdBasis (Matrix.toEuclideanLin A) i.1 k) =
      (Matrix.of fun k (i : posSingularIdx A) => svdImage (Matrix.toEuclideanLin A) i.1 k) *
        Matrix.diagonal fun i : posSingularIdx A =>
          (singularValues (Matrix.toEuclideanLin A) i.1 : 𝕜) := by
  ext k i
  -- column `i`: `A eᵢ = T eᵢ = sᵢ fᵢ`
  have h := congrFun (congrArg WithLp.ofLp (svdBasis_image_eq (Matrix.toEuclideanLin A) i.1)) k
  rw [ofLp_toEuclideanLin_apply] at h
  rw [Matrix.mul_diagonal, Matrix.of_apply, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  simp only [Matrix.mulVec, dotProduct, PiLp.smul_apply] at h
  rw [h, smul_eq_mul, mul_comm]

/-- Second step of Axler's proof of 7.80: {lit}`A C C* = A`. Check on the basis {lit}`e`:
for {lit}`eⱼ ∈ span(e₁, …, eₘ)` we have {lit}`C C* eⱼ = eⱼ`, while for the remaining
{lit}`eⱼ ∈ span(e₁, …, eₘ)⟂` both {lit}`C* eⱼ = 0` and {lit}`A eⱼ = 0` (from 7.81). -/
theorem matrix_svd_ACC {p n : ℕ} (A : Matrix (Fin p) (Fin n) 𝕜) :
    A * (Matrix.of fun k (i : posSingularIdx A) => svdBasis (Matrix.toEuclideanLin A) i.1 k) *
      (Matrix.of fun k (i : posSingularIdx A) => svdBasis (Matrix.toEuclideanLin A) i.1 k)ᴴ = A := by
  set T := Matrix.toEuclideanLin A
  set C : Matrix (Fin n) (posSingularIdx A) 𝕜 := Matrix.of fun k i => svdBasis T i.1 k with hC
  -- `C* eⱼ` is the `j`-th standard basis vector if `sⱼ ≠ 0` and `0` otherwise
  have hCe : ∀ j, Cᴴ *ᵥ WithLp.ofLp (svdBasis T j) = fun i => if i.1 = j then 1 else 0 := by
    intro j; funext i
    rw [← orthonormal_iff_ite.mp (svdBasis T).orthonormal i.1 j, PiLp.inner_apply]
    simp [Matrix.mulVec, dotProduct, hC, Matrix.conjTranspose_apply, RCLike.inner_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  apply Matrix.toEuclideanLin.injective
  apply (svdBasis T).toBasis.ext
  intro j
  rw [OrthonormalBasis.coe_toBasis]
  apply WithLp.ofLp_injective 2
  rw [ofLp_toEuclideanLin_apply, ofLp_toEuclideanLin_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCe]
  by_cases hj : singularValues T j = 0
  · -- `eⱼ ⊥ span(e₁, …, eₘ)`: `C* eⱼ = 0` and `A eⱼ = T eⱼ = sⱼ fⱼ = 0`
    have h0 : (fun i : posSingularIdx A => if i.1 = j then (1 : 𝕜) else 0) = 0 := by
      funext i; exact ite_eq_right (fun h => i.2 (by rw [h]; exact hj))
    have hT0 := congrArg WithLp.ofLp (svdBasis_image_eq T j)
    rw [ofLp_toEuclideanLin_apply] at hT0
    rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero, hT0, hj]
    simp
  · -- `eⱼ ∈ span(e₁, …, eₘ)`: `C C* eⱼ = eⱼ`
    have h1 : (fun i : posSingularIdx A => if i.1 = j then (1 : 𝕜) else 0) = Pi.single ⟨j, hj⟩ 1 := by
      funext i; by_cases h : i.1 = j
      · have : i = ⟨j, hj⟩ := Subtype.ext h
        subst this; simp
      · rw [ite_eq_right h, Pi.single_eq_of_ne (fun h' => h (congrArg Subtype.val h'))]
    rw [h1, Matrix.mulVec_single_one]
    congr 1

open scoped ComplexOrder in
/-- 7.80 over the index set {name}`posSingularIdx` {lit}`A`; {lit}`matrix_svd` reindexes
it by {lit}`Fin A.rank`. -/
theorem matrix_svd_posSingularIdx {p n : ℕ} (A : Matrix (Fin p) (Fin n) 𝕜) :
    ∃ (B : Matrix (Fin p) (posSingularIdx A) 𝕜) (C : Matrix (Fin n) (posSingularIdx A) 𝕜)
      (D : Matrix (posSingularIdx A) (posSingularIdx A) 𝕜),
      Orthonormal 𝕜 (fun i => (WithLp.toLp 2 (B.col i) : EuclideanSpace 𝕜 (Fin p))) ∧
        Orthonormal 𝕜 (fun i => (WithLp.toLp 2 (C.col i) : EuclideanSpace 𝕜 (Fin n))) ∧
        D.IsDiag ∧ (∀ i, 0 < D i i) ∧ A = B * D * Cᴴ := by
  classical
  set T := Matrix.toEuclideanLin A with hTdef
  refine ⟨Matrix.of fun k i => svdImage T i.1 k, Matrix.of fun k i => svdBasis T i.1 k,
    Matrix.diagonal fun i => (singularValues T i.1 : 𝕜),
    (LADR.Section_7D.orthonormal_columns_iff _).mpr ?_,
    (LADR.Section_7D.orthonormal_columns_iff _).mpr ?_,
    fun _ _ hij => Matrix.diagonal_apply_ne _ hij, fun i => ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply,
      ← orthonormal_iff_ite.mp (svdImage_orthonormal T) i j, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.inner_apply, RCLike.star_def]
    ring
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply,
      ← orthonormal_iff_ite.mp
        ((svdBasis T).orthonormal.comp Subtype.val Subtype.val_injective) i j, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.inner_apply, RCLike.star_def,
      Function.comp_apply]
    ring
  · -- the diagonal entries are positive reals: `sᵢ ≥ 0` and `sᵢ ≠ 0`
    rw [Matrix.diagonal_apply_eq, RCLike.ofReal_pos]
    exact lt_of_le_of_ne (singularValues_nonneg T i.1) (Ne.symm i.2)
  · -- Axler: `A C = B D` and `A C C* = A`, so `A = A C C* = B D C*`
    have h := matrix_svd_ACC A
    rw [matrix_svd_AC A] at h
    exact h.symm

open scoped ComplexOrder in
/-- 7.80 Matrix version of the SVD: a {lit}`p`-by-{lit}`n` matrix {lit}`A` of rank
{lit}`m` is {lit}`B D Cᴴ` with {lit}`B` ({lit}`p`-by-{lit}`m`) and {lit}`C` ({lit}`n`-by-{lit}`m`)
having orthonormal columns and {lit}`D` ({lit}`m`-by-{lit}`m`) diagonal with positive
entries. Axler's {lit}`m ≥ 1` is unnecessary. -/
theorem matrix_svd {p n : ℕ} (A : Matrix (Fin p) (Fin n) 𝕜) :
    ∃ (B : Matrix (Fin p) (Fin A.rank) 𝕜) (C : Matrix (Fin n) (Fin A.rank) 𝕜)
      (D : Matrix (Fin A.rank) (Fin A.rank) 𝕜),
      Orthonormal 𝕜 (fun i => (WithLp.toLp 2 (B.col i) : EuclideanSpace 𝕜 (Fin p))) ∧
        Orthonormal 𝕜 (fun i => (WithLp.toLp 2 (C.col i) : EuclideanSpace 𝕜 (Fin n))) ∧
        D.IsDiag ∧ (∀ i, 0 < D i i) ∧ A = B * D * Cᴴ := by
  obtain ⟨B, C, D, hB, hC, hD, hpos, hA⟩ := matrix_svd_posSingularIdx A
  let σ : Fin A.rank ≃ posSingularIdx A :=
    (Fintype.equivFinOfCardEq (rank_eq_card_posSingularIdx A).symm).symm
  refine ⟨B.submatrix id σ, C.submatrix id σ, D.submatrix σ σ, hB.comp σ σ.injective,
    hC.comp σ σ.injective, hD.submatrix σ.injective, fun i => hpos (σ i), ?_⟩
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, ← hA]

/-! # Exercises 7E -/

/-- 7E.1 {lit}`T = 0` if and only if all singular values of {lit}`T` are {lit}`0`. -/
theorem exercise_7E_1 (T : V →ₗ[𝕜] W) :
    T = 0 ↔ ∀ i, singularValues T i = 0 := by
  -- => if T = 0, then T ei = 0 too, but by decomposition T ei = ∑_j sj ⟪ej, ei⟫ fj = si fi,
  --    since fj ≠ 0, si = 0, for all i
  -- <= by the SVF formula T v = ∑ i, si ⟪ei, v⟫ fi = 0, thus T = 0
  constructor
  · intro hT i
    by_contra hs
    have h : (singularValues T i : 𝕜) • svdImage T i = 0 := by
      rw [← svdBasis_image_eq, hT, LinearMap.zero_apply]
    rw [smul_eq_zero] at h
    exact h.elim (fun h => hs (by exact_mod_cast h))
      ((svdImage_orthonormal T).ne_zero ⟨i, hs⟩)
  · intro hs
    ext v
    rw [svd_apply, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [hs i, RCLike.ofReal_zero, zero_smul]

/-- 7E.2 For {lit}`s > 0`, {lit}`s` is a singular value of {lit}`T` iff there exist
nonzero {lit}`v ∈ V`, {lit}`w ∈ W` with {lit}`T v = s w` and {lit}`T* w = s v`
(a *Schmidt pair*). -/
theorem exercise_7E_2 (T : V →ₗ[𝕜] W) {s : ℝ} (hs : 0 < s) :
    (∃ i, singularValues T i = s) ↔
      ∃ (v : V) (w : W), v ≠ 0 ∧ w ≠ 0 ∧
        T v = (s : 𝕜) • w ∧ T∗ w = (s : 𝕜) • v := by
  -- => if singular value > 0, take corresponding ei and fi.
  --    T ei = si fi, and T* fi = si ei as expected.
  -- <= combine to get T∗T v = s^2 v, which means s² is eigenvalue of T∗T,
  --    which is the definition of singular value (together with s < 0, to pick the right root)
  constructor
  · rintro ⟨i, rfl⟩
    have hi : singularValues T i ≠ 0 := hs.ne'
    refine ⟨svdBasis T i, svdImage T i, svdBasis_ne_zero T i,
      (svdImage_orthonormal T).ne_zero ⟨i, hi⟩, svdBasis_image_eq T i, ?_⟩
    have hne : (singularValues T i : 𝕜) ≠ 0 := by exact_mod_cast hi
    rw [svdImage, ite_eq_right hi, map_smul, ← LinearMap.comp_apply, adjComp_apply_svdBasis,
      smul_smul, RCLike.ofReal_pow, sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · rintro ⟨v, w, hv, -, hTv, hTw⟩
    have hev : (T∗ ∘ₗ T) v = ((s ^ 2 : ℝ) : 𝕜) • v := by
      rw [LinearMap.comp_apply, hTv, map_smul, hTw, smul_smul, RCLike.ofReal_pow, sq]
    have hpos : 0 < finrank 𝕜 (Module.End.eigenspace (T∗ ∘ₗ T) ((s ^ 2 : ℝ) : 𝕜)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨v, Module.End.mem_eigenspace_iff.mpr hev⟩, by simpa using hv⟩
    rw [finrank_eigenspace_of_orthonormalBasis (svdBasis T) _ (adjComp_apply_svdBasis T),
      Fintype.card_pos_iff] at hpos
    obtain ⟨i, hi⟩ := hpos
    have hsq : singularValues T i ^ 2 = s ^ 2 := by exact_mod_cast hi
    exact ⟨i, (pow_left_inj₀ (singularValues_nonneg T i) hs.le two_ne_zero).mp hsq⟩

/-- Reading the singular values off an orthonormal eigenbasis of {lit}`T* T` exhibited by
hand, with the eigenvalues listed in decreasing order: by
{name}`eigenvalues_multiset_eq_of_orthonormalBases` they are the eigenvalues on
{name}`svdBasis`, and two decreasing lists with the same entries agree. -/
theorem ofFn_singularValues_of_orthonormalBasis {m : ℕ} (T : V →ₗ[𝕜] W)
    (b : OrthonormalBasis (Fin m) 𝕜 V) (d : Fin m → ℝ) (hd : Antitone d)
    (hb : ∀ i, (T∗ ∘ₗ T) (b i) = ((d i : ℝ) : 𝕜) • b i) :
    List.ofFn (singularValues T) = List.ofFn fun i => Real.sqrt (d i) := by
  have hmul := eigenvalues_multiset_eq_of_orthonormalBases (svdBasis T) (svdEigenvalues T)
    (adjComp_apply_svdBasis_eigenvalue T) b d hb
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at hmul
  have hl : List.ofFn (svdEigenvalues T) = List.ofFn d :=
    List.Perm.eq_of_pairwise' (r := (· ≥ ·))
      (List.pairwise_ofFn.mpr fun _ _ h => svdEigenvalues_antitone T h.le)
      (List.pairwise_ofFn.mpr fun _ _ h => hd h.le) hmul
  have := congrArg (List.map Real.sqrt) hl
  rw [List.map_ofFn, List.map_ofFn] at this
  exact this

/-- For a matrix {lit}`A`, the operator {lit}`T* T` has matrix {lit}`Aᴴ A`. -/
theorem adjComp_toEuclideanLin {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    (Matrix.toEuclideanLin A)∗ ∘ₗ Matrix.toEuclideanLin A = Matrix.toEuclideanLin (Aᴴ * A) := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  ext v
  simp only [LinearMap.comp_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec]

/-- The answer to 7E.3: {lit}`T(x, y) = (5y, 0)`. -/
noncomputable def T_7E_3 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanLin !![0, 5; 0, 0]

theorem T_7E_3_apply (z : EuclideanSpace ℂ (Fin 2)) :
    T_7E_3 z 0 = 5 * z 1 ∧ T_7E_3 z 1 = 0 := by
  constructor <;> simp [T_7E_3, Matrix.toLpLin_apply, dotProduct]

/-- 7E.3 An operator on {lit}`ℂ²` whose only eigenvalue is {lit}`0` and whose singular
values are {lit}`5, 0`. -/
theorem exercise_7E_3 :
    (∀ μ : ℂ, HasEigenvalue T_7E_3 μ ↔ μ = 0) ∧
      List.ofFn (singularValues T_7E_3) = [5, 0] := by
  -- use T = (0 5;  0 0), T*T = (25 0; 0 0) so singular values are 5 and 0.
  -- but T(x,y) = (5y, 0), so λ y = 0, either λ = 0 (with eigenvectors (x,0))
  -- or y = 0, thus x = 0, so there are no other eigenvectors.
  refine ⟨fun μ => ⟨fun h => ?_, ?_⟩, ?_⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have hTv := hv.apply_eq_smul
    have h0 := congrArg (· 0) hTv
    have h1 := congrArg (· 1) hTv
    simp only [T_7E_3_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
    by_contra hμ
    have hv1 : v 1 = 0 := by simpa [hμ] using h1.symm
    have hv0 : v 0 = 0 := by simpa [hμ, hv1] using h0.symm
    exact hv.2 (by ext i; fin_cases i <;> simp [hv0, hv1])
  · rintro rfl
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := EuclideanSpace.single 0 1) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, zero_smul]
      ext i; fin_cases i <;> simp [T_7E_3_apply]
    · simp
  · have hb : ∀ i, (T_7E_3∗ ∘ₗ T_7E_3)
        (((EuclideanSpace.basisFun (Fin 2) ℂ).reindex (Equiv.swap 0 1)) i)
        = ((![(25 : ℝ), 0] i : ℝ) : ℂ) •
          ((EuclideanSpace.basisFun (Fin 2) ℂ).reindex (Equiv.swap 0 1)) i := by
      intro i
      rw [T_7E_3, adjComp_toEuclideanLin]
      ext k
      fin_cases i <;> fin_cases k <;>
        norm_num [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          map_ofNat]
    have hanti : Antitone ![(25 : ℝ), 0] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [ofFn_singularValues_of_orthonormalBasis _ _ _ hanti hb]
    simp [List.ofFn_succ, show Real.sqrt 25 = 5 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Pythagoras (6.12) for real multiples of orthogonal vectors. -/
theorem norm_sq_smul_add_smul_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {x y : E} (h : ⟪x, y⟫_𝕜 = 0) (α β : ℝ) :
    ‖(α : 𝕜) • x + (β : 𝕜) • y‖ ^ 2 = α ^ 2 * ‖x‖ ^ 2 + β ^ 2 * ‖y‖ ^ 2 := by
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (by rw [inner_smul_left, inner_smul_right, h, mul_zero, mul_zero]),
    norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal, ← sq_abs α, ← sq_abs β]
  ring

/-- 7E.4 With {lit}`s₁` the largest and {lit}`sₙ` the smallest singular value,
{lit}`{‖Tv‖ : ‖v‖ = 1} = [sₙ, s₁]`. -/
theorem exercise_7E_4 (T : V →ₗ[𝕜] W) (s₁ sₙ : ℝ)
    (h1 : IsGreatest (Set.range (singularValues T)) s₁)
    (hn : IsLeast (Set.range (singularValues T)) sₙ) :
    {r : ℝ | ∃ v : V, ‖v‖ = 1 ∧ ‖T v‖ = r} = Set.Icc sₙ s₁ := by
  -- using SVD formula ‖Tv‖² = ∑_i si² ∣⟪ei, v⟫∣² since fi is orthonormal basis
  -- taking max and min for si , one gets ‖T v‖² ≤ s₁² ∑∣⟪ei, v⟫∣² = s₁² ‖v‖² = s₁²
  -- and similarly ‖T v‖² ≥ sₙ² ∑∣⟪ei, v⟫∣² = sₙ² ‖v‖² = sₙ²
  -- so ‖T v‖ ∈ [sₙ, s₁] for all unit vectors v
  -- to show surjectivity onto [sₙ, s₁]
  -- take v = √a e1 + √(1-a) en for a in [0,1]
  -- then ‖T v‖² = a s₁² + (1-a) sₙ², which covers the whole interval [sₙ², s₁²] as a varies in [0,1]
  classical
  obtain ⟨⟨i₁, hi₁⟩, h1u⟩ := h1
  obtain ⟨⟨iₙ, hiₙ⟩, hnl⟩ := hn
  have hsₙ : 0 ≤ sₙ := hiₙ ▸ singularValues_nonneg T iₙ
  have hs₁ : 0 ≤ s₁ := hi₁ ▸ singularValues_nonneg T i₁
  have hnorm : ∀ v, ‖T v‖ ^ 2
      = ∑ i, singularValues T i ^ 2 * ‖⟪svdBasis T i, v⟫_𝕜‖ ^ 2 := by
    intro v
    have hsvd := isSVD_svdIndex T
    have h : ⟪T v, T v⟫_𝕜 = ∑ k : svdIndex T,
        conj ((singularValues T k : 𝕜) * ⟪svdBasis T k, v⟫_𝕜) *
          ((singularValues T k : 𝕜) * ⟪svdBasis T k, v⟫_𝕜) := by
      rw [hsvd.apply_eq v]
      simp_rw [smul_smul]
      exact hsvd.orthonormal_right.inner_sum _ _ _
    simp_rw [RCLike.conj_mul, norm_mul, RCLike.norm_ofReal, inner_self_eq_norm_sq_to_K] at h
    have h' : ‖T v‖ ^ 2 = ∑ k : svdIndex T,
        singularValues T k ^ 2 * ‖⟪svdBasis T k, v⟫_𝕜‖ ^ 2 := by
      have := congrArg RCLike.re h
      simp only [← RCLike.ofReal_pow, RCLike.ofReal_re, ← RCLike.ofReal_sum] at this
      rw [this]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, sq_abs]
    rw [h', ← Finset.sum_subtype (Finset.univ.filter fun i => singularValues T i ≠ 0)
      (fun i => by simp) (fun i => singularValues T i ^ 2 * ‖⟪svdBasis T i, v⟫_𝕜‖ ^ 2)]
    exact Finset.sum_filter_of_ne fun i _ h0 hi => h0 (by rw [hi]; ring)
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · -- so ‖T v‖ ∈ [sₙ, s₁] for all unit vectors v
    rintro ⟨v, hv, rfl⟩
    have hpar : ∑ i, ‖⟪svdBasis T i, v⟫_𝕜‖ ^ 2 = 1 := by
      rw [(svdBasis T).sum_sq_norm_inner_right, hv, one_pow]
    constructor
    · refine (pow_le_pow_iff_left₀ hsₙ (norm_nonneg _) two_ne_zero).mp ?_
      rw [hnorm, ← mul_one (sₙ ^ 2), ← hpar, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hsₙ (hnl ⟨i, rfl⟩) 2) (sq_nonneg _)
    · refine (pow_le_pow_iff_left₀ (norm_nonneg _) hs₁ two_ne_zero).mp ?_
      rw [hnorm, ← mul_one (s₁ ^ 2), ← hpar, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (singularValues_nonneg T i) (h1u ⟨i, rfl⟩) 2) (sq_nonneg _)
  · rintro ⟨hrn, hr1⟩
    rcases eq_or_lt_of_le (hrn.trans hr1) with heq | hlt
    · refine ⟨svdBasis T i₁, (svdBasis T).orthonormal.1 i₁, ?_⟩
      rw [norm_image_svdBasis, hi₁]
      linarith
    have hne : i₁ ≠ iₙ := by rintro rfl; rw [hi₁] at hiₙ; linarith
    have hsq : sₙ ^ 2 < s₁ ^ 2 := pow_lt_pow_left₀ hlt hsₙ two_ne_zero
    set a := (r ^ 2 - sₙ ^ 2) / (s₁ ^ 2 - sₙ ^ 2) with ha
    have ha0 : 0 ≤ a := div_nonneg (by nlinarith) (by linarith)
    have ha1 : a ≤ 1 := (div_le_one (by linarith)).mpr (by nlinarith)
    refine ⟨((Real.sqrt a : ℝ) : 𝕜) • svdBasis T i₁ +
      ((Real.sqrt (1 - a) : ℝ) : 𝕜) • svdBasis T iₙ, ?_, ?_⟩
    · rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
        norm_sq_smul_add_smul_of_inner_eq_zero ((svdBasis T).orthonormal.2 hne),
        (svdBasis T).orthonormal.1, (svdBasis T).orthonormal.1,
        Real.sq_sqrt ha0, Real.sq_sqrt (by linarith)]
      ring
    · rw [← pow_left_inj₀ (norm_nonneg _) (hsₙ.trans hrn) two_ne_zero, map_add, map_smul,
        map_smul, norm_sq_smul_add_smul_of_inner_eq_zero
          (by rw [inner_image_svdBasis, ite_eq_right hne]),
        norm_image_svdBasis, norm_image_svdBasis, hi₁, hiₙ,
        Real.sq_sqrt ha0, Real.sq_sqrt (by linarith), ha]
      field_simp
      ring

/-- The answer to 7E.5. -/
noncomputable def singularValues_7E_5 : Fin 2 → ℝ := ![4, 1]

/-- 7E.5 The singular values of {lit}`T(x, y) = (−4y, x)` on {lit}`ℂ²`. -/
theorem exercise_7E_5 (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
    (hT : ∀ z : EuclideanSpace ℂ (Fin 2), T z = !₂[-4 * z 1, z 0]) :
    List.ofFn (singularValues T) = List.ofFn singularValues_7E_5 := by
  -- T* T = (16 0; 0 1), so singular values are 4 and 1.
  have hTA : T = Matrix.toEuclideanLin !![0, -4; 1, 0] := by
    ext z i
    fin_cases i <;> simp [hT, Matrix.toLpLin_apply, dotProduct]
  have hb : ∀ i, (T∗ ∘ₗ T)
      (((EuclideanSpace.basisFun (Fin 2) ℂ).reindex (Equiv.swap 0 1)) i)
      = ((![(16 : ℝ), 1] i : ℝ) : ℂ) •
        ((EuclideanSpace.basisFun (Fin 2) ℂ).reindex (Equiv.swap 0 1)) i := by
    intro i
    rw [hTA, adjComp_toEuclideanLin]
    ext k
    fin_cases i <;> fin_cases k <;>
      norm_num [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat]
  have hanti : Antitone ![(16 : ℝ), 1] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [ofFn_singularValues_of_orthonormalBasis _ _ _ hanti hb]
  simp [List.ofFn_succ, singularValues_7E_5, show Real.sqrt 16 = 4 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-! 7E.6 is set in {lit}`𝒫₂(ℝ)` with Example 6.34's inner product
{lit}`⟨p, q⟩ = ∫₋₁¹ pq`. The instance on {lit}`Polynomial.degreeLT ℝ 3` is 7A.14's
{lit}`∫₀¹ pq` ({name}`LADR.Section_7A.inner_p2`), so we use a type synonym
{lit}`P2Sym` whose inner product is pulled back from {lit}`C[-1, 1]`. -/

/-- {lit}`𝒫₂(ℝ)` with the inner product {lit}`⟨p, q⟩ = ∫₋₁¹ pq` of Example 6.34. -/
def P2Sym : Type := Polynomial.degreeLT ℝ 3

namespace P2Sym

noncomputable instance : AddCommGroup P2Sym :=
  inferInstanceAs (AddCommGroup (Polynomial.degreeLT ℝ 3))

noncomputable instance : Module ℝ P2Sym := inferInstanceAs (Module ℝ (Polynomial.degreeLT ℝ 3))

/-- The underlying polynomial. -/
noncomputable def toPoly : P2Sym →ₗ[ℝ] Polynomial ℝ := (Polynomial.degreeLT ℝ 3).subtype

theorem toPoly_injective : Function.Injective toPoly := Subtype.val_injective

/-- The inclusion {lit}`𝒫₂(ℝ) → C[-1, 1]`. -/
noncomputable def toL2 : P2Sym →ₗ[ℝ] L2C (-1) 1 := (Section_6C.polyL2 (-1) 1).comp toPoly

theorem toL2_injective : Function.Injective toL2 := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have hroot : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (toPoly p).IsRoot x := fun x hx =>
    congrArg (fun f : C(Set.Icc (-1 : ℝ) 1, ℝ) => f ⟨x, hx⟩) hp
  exact toPoly_injective ((Polynomial.eq_zero_of_infinite_isRoot _
    ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono hroot)).trans toPoly.map_zero.symm)

noncomputable instance : NormedAddCommGroup P2Sym :=
  NormedAddCommGroup.induced _ _ toL2 toL2_injective

noncomputable instance : InnerProductSpace ℝ P2Sym := InnerProductSpace.induced toL2

instance : FiniteDimensional ℝ P2Sym :=
  Module.Finite.equiv (Polynomial.degreeLTEquiv ℝ 3).symm

theorem finrank_eq : finrank ℝ P2Sym = 3 := by
  rw [show finrank ℝ P2Sym = finrank ℝ (Fin 3 → ℝ) from
    (Polynomial.degreeLTEquiv ℝ 3).finrank_eq, Module.finrank_fin_fun]

/-- The element of {lit}`𝒫₂(ℝ)` given by a polynomial of degree {lit}`< 3`. -/
noncomputable def ofPoly (q : Polynomial ℝ) (hq : q.natDegree < 3) : P2Sym :=
  ⟨q, Polynomial.mem_degreeLT.mpr (Polynomial.degree_le_natDegree.trans_lt
    (by exact_mod_cast hq))⟩

@[simp] theorem toPoly_ofPoly (q : Polynomial ℝ) (hq : q.natDegree < 3) :
    toPoly (ofPoly q hq) = q := rfl

end P2Sym

/-- The answer to 7E.6. -/
-- othronomal basis from ch6 is
-- p0 = √1/2, p1 = √3/2x, p2 = √45/8(x^2-1/3)
-- Then diff operator D looks like (0 √3 0; 0 0 √15; 0 0 0) in this basis
-- D∗ is (0 0 0; √3 0 0; 0 √15 0) in this basis
-- do D∗D = (0 0 0; 0 3 0; 0 0 15) in this basis
-- singular values being the root - √15, √3, 0
noncomputable def singularValues_7E_6 : Fin 3 → ℝ := ![Real.sqrt 15, Real.sqrt 3, 0]

open Polynomial in
/-- 7E.6 The singular values of differentiation on {lit}`𝒫₂(ℝ)` with the inner
product of Example 6.34, {lit}`⟨p, q⟩ = ∫₋₁¹ pq` ({name}`P2Sym`). -/
theorem exercise_7E_6 (D : P2Sym →ₗ[ℝ] P2Sym)
    (hD : ∀ p : P2Sym, P2Sym.toPoly (D p) = (P2Sym.toPoly p).derivative) :
    List.ofFn (singularValues D) = List.ofFn singularValues_7E_6 := by
  -- othronomal basis from ch6 is p0 = √1/2, p1 = √3/2x, p2 = √45/8(x^2-1/3)
  let p : Fin 3 → P2Sym := ![
    P2Sym.ofPoly (C (Real.sqrt 2)⁻¹) (by compute_degree!),
    P2Sym.ofPoly (C (Real.sqrt (3 / 2)) * X) (by compute_degree!),
    P2Sym.ofPoly (C (Real.sqrt (45 / 8)) * (X ^ 2 - C (1 / 3))) (by compute_degree!)]
  have hL2 : P2Sym.toL2 ∘ p = ![(Real.sqrt 2)⁻¹ • Section_6B.legendre0,
      Real.sqrt (3 / 2) • Section_6B.legendre1, Real.sqrt (45 / 8) • Section_6B.legendre2] := by
    funext i
    fin_cases i <;> refine ContinuousMap.ext fun x => ?_ <;>
      show Polynomial.eval (x : ℝ) _ = ((_ : ℝ) • (_ : C(Set.Icc (-1 : ℝ) 1, ℝ))) x <;>
      simp [p, Section_6B.legendre0, Section_6B.legendre1, Section_6B.legendre2]
  have hp : Orthonormal ℝ p := by
    have h := Section_6B.legendre_orthonormal
    rw [← hL2] at h
    exact orthonormal_iff_ite.mpr fun i j => orthonormal_iff_ite.mp h i j
  -- in decreasing order of the eigenvalues of D∗D: p2, p1, p0
  have hc : Orthonormal ℝ (p ∘ Fin.rev) := hp.comp _ Fin.rev_injective
  let c : OrthonormalBasis (Fin 3) ℝ P2Sym :=
    (basisOfOrthonormalOfCardEqFinrank hc (by rw [Fintype.card_fin, P2Sym.finrank_eq])
      ).toOrthonormalBasis (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hc)
  have hcp : ∀ i, c i = p (Fin.rev i) := fun i => by
    simp [c, coe_basisOfOrthonormalOfCardEqFinrank]
  -- Then diff operator D looks like (0 √3 0; 0 0 √15; 0 0 0) in this basis
  have hD0 : D (p 0) = 0 := P2Sym.toPoly_injective (by simp [hD, p])
  have hD1 : D (p 1) = Real.sqrt 3 • p 0 := P2Sym.toPoly_injective (by
    rw [hD, map_smul]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, P2Sym.toPoly_ofPoly]
    rw [derivative_C_mul_X, Polynomial.smul_C, smul_eq_mul]
    congr 1
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv])
  have hD2 : D (p 2) = Real.sqrt 15 • p 1 := P2Sym.toPoly_injective (by
    rw [hD, map_smul]
    show derivative (C (Real.sqrt (45 / 8)) * (X ^ 2 - C (1 / 3)))
      = Real.sqrt 15 • (C (Real.sqrt (3 / 2)) * X)
    have e1 : 2 * Real.sqrt (45 / 8) = Real.sqrt (45 / 2) := by
      rw [show (45 / 2 : ℝ) = 2 ^ 2 * (45 / 8) by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have e2 : Real.sqrt 15 * Real.sqrt (3 / 2) = Real.sqrt (45 / 2) := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← C_mul, e2, ← e1]
    simp [derivative_mul, map_mul, C_ofNat]
    ring)
  -- so the images D p0, D p1, D p2 are orthogonal, with ‖D p₀‖ = 0, ‖D p₁‖ = √3, ‖D p₂‖ = √15
  have hinner : ∀ i j, ⟪D (p i), D (p j)⟫_ℝ
      = if i = j then ![(0 : ℝ), 3, 15] i else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hD0, hD1, hD2, real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp hp, norm_smul, hp.1]
  -- D∗D = (0 0 0; 0 3 0; 0 0 15) in this basis
  have hDD : ∀ i, (D∗ ∘ₗ D) (c i) = ((![(15 : ℝ), 3, 0] i : ℝ) : ℝ) • c i := by
    intro i
    conv_lhs => rw [← c.sum_repr' ((D∗ ∘ₗ D) (c i))]
    simp_rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, hcp, hinner,
      ite_smul, zero_smul, Fin.rev_inj]
    rw [Finset.sum_ite_eq' Finset.univ i fun x => ![(0 : ℝ), 3, 15] x.rev • p x.rev]
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    fin_cases i <;> rfl
  -- singular values being the root - √15, √3, 0
  have hanti : Antitone ![(15 : ℝ), 3, 0] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    norm_num
  rw [ofFn_singularValues_of_orthonormalBasis _ _ _ hanti hDD]
  simp [List.ofFn_succ, singularValues_7E_6]

/-- The common core of 7E.7(a) and (b): a normal {lit}`T` with an orthonormal eigenbasis
{lit}`T bᵢ = dᵢ bᵢ`. Then {lit}`T* bᵢ = conj dᵢ bᵢ` (7.21(e)), so {lit}`T* T` is diagonal
with entries {lit}`|dᵢ|²`, and the {lit}`dᵢ` list each eigenvalue as many times as the
dimension of its eigenspace. -/
theorem singularValues_eq_norm_eigenvalues (T : V →ₗ[𝕜] V) (hN : IsStarNormal T) {m n : ℕ}
    (b : OrthonormalBasis (Fin m) 𝕜 V) (d : Fin m → 𝕜) (hb : ∀ i, T (b i) = d i • b i)
    (ev : Fin n → 𝕜)
    (hev : ∀ μ : 𝕜, Fintype.card {i // ev i = μ} = finrank 𝕜 (Module.End.eigenspace T μ)) :
    Multiset.map (singularValues T) Finset.univ.val
      = Multiset.map (fun i => ‖ev i‖) Finset.univ.val := by
  classical
  -- T∗T is diagonal with |d₁|², …, |dₘ|² on the diagonal
  have hTT : ∀ i, (T∗ ∘ₗ T) (b i) = ((‖d i‖ ^ 2 : ℝ) : 𝕜) • b i := by
    intro i
    rw [LinearMap.comp_apply, hb, map_smul,
      (LADR.Section_7A.eigenvector_adjoint hN (b i) (d i)).mp (hb i), smul_smul, mul_comm,
      RCLike.conj_mul, RCLike.ofReal_pow]
  have hmul := eigenvalues_multiset_eq_of_orthonormalBases (svdBasis T)
    (fun i => singularValues T i ^ 2) (adjComp_apply_svdBasis T) b (fun i => ‖d i‖ ^ 2) hTT
  -- taking square roots
  have hsq := congrArg (Multiset.map Real.sqrt) hmul
  simp only [Multiset.map_map, Function.comp_def, Real.sqrt_sq (singularValues_nonneg T _),
    Real.sqrt_sq (norm_nonneg _)] at hsq
  rw [hsq]
  -- d and ev list the same eigenvalues with the same multiplicities
  have hd : Multiset.map d Finset.univ.val = Multiset.map ev Finset.univ.val := by
    refine Multiset.ext.mpr fun μ => ?_
    have h := finrank_eigenspace_of_orthonormalBasis b d hb μ
    rw [← hev μ, Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_val,
      ← Finset.card_val, Finset.filter_val, Finset.filter_val] at h
    rw [Multiset.count_map, Multiset.count_map]
    simpa only [eq_comm] using h
  have := congrArg (Multiset.map (‖·‖)) hd
  simpa only [Multiset.map_map, Function.comp_def] using this

/-- 7E.7(a) For self-adjoint {lit}`T`, let {lit}`λ₁, …, λₙ` be the eigenvalues of
{lit}`T`, each listed as many times as the dimension of its eigenspace. Then the singular
values of {lit}`T` are {lit}`|λ₁|, …, |λₙ|` sorted into decreasing order; since
{name}`singularValues` is already decreasing, this is an equality of multisets. -/
theorem exercise_7E_7a (T : V →ₗ[𝕜] V) (hT : LinearMap.IsSymmetric T) {n : ℕ} (ev : Fin n → 𝕜)
    (hev : ∀ μ : 𝕜, Fintype.card {i // ev i = μ} = finrank 𝕜 (Module.End.eigenspace T μ)) :
    Multiset.map (singularValues T) Finset.univ.val
      = Multiset.map (fun i => ‖ev i‖) Finset.univ.val := by
  -- using spectral theorem for self-adjoint operators, find diagonalizing orthonormal basis
  -- then T has a diagonal matrix, so T∗T is a diagonal matrix with |λ₁|², …, |λₙ|² on the diagonal
  -- where λ₁, …, λₙ are the eigenvalues of T. by taking square roots, we get the singular values |λ₁|, …, |λₙ|.
  obtain ⟨m, b, μ, hb⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors T hT
  exact singularValues_eq_norm_eigenvalues T
    ((LinearMap.isSymmetric_iff_isSelfAdjoint T).mp hT).isStarNormal b _ hb ev hev

/-- 7E.7(b) The same for normal {lit}`T` over {lit}`ℂ`. -/
theorem exercise_7E_7b {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) (hT : IsStarNormal T) {n : ℕ} (ev : Fin n → ℂ)
    (hev : ∀ μ : ℂ, Fintype.card {i // ev i = μ} = finrank ℂ (Module.End.eigenspace T μ)) :
    Multiset.map (singularValues T) Finset.univ.val
      = Multiset.map (fun i => ‖ev i‖) Finset.univ.val := by
  -- same a) but using the spectral theorem for normal operators over ℂ.
  obtain ⟨m, b, hb⟩ := LADR.Section_7B.complex_spectral T hT
  exact singularValues_eq_norm_eigenvalues T hT b _ hb ev hev

/-- The formula behind 7E.8(c)–(d): {lit}`T* T v = ∑ sₖ² ⟨v, eₖ⟩ eₖ`, from 7.77 and the
SVD formula for {lit}`T`. -/
theorem IsSVD.adjComp_apply {ι : Type*} [Fintype ι] {T : V →ₗ[𝕜] W} {s : ι → ℝ}
    {e : ι → V} {f : ι → W} (h : IsSVD T s e f) (v : V) :
    (T∗ ∘ₗ T) v = ∑ k, ((s k) ^ 2 : 𝕜) • ⟪e k, v⟫_𝕜 • e k := by
  rw [LinearMap.comp_apply, h.adjoint_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hf : ⟪f k, T v⟫_𝕜 = (s k : 𝕜) * ⟪e k, v⟫_𝕜 := by
    rw [h.apply_eq v]
    simp_rw [smul_smul]
    exact h.orthonormal_right.inner_right_fintype _ k
  rw [hf, smul_smul, ← mul_assoc, sq, smul_smul]

/-- 7E.8(d), the computation: plug {lit}`eₖ` into {name}`IsSVD.adjComp_apply` and use the
orthonormality of {lit}`e`. -/
theorem IsSVD.adjComp_apply_left {ι : Type*} [Fintype ι] {T : V →ₗ[𝕜] W} {s : ι → ℝ}
    {e : ι → V} {f : ι → W} (h : IsSVD T s e f) (k : ι) :
    (T∗ ∘ₗ T) (e k) = ((s k) ^ 2 : 𝕜) • e k := by
  classical
  rw [h.adjComp_apply, Finset.sum_eq_single k
      (fun i _ hik => by rw [h.orthonormal_left.2 hik, zero_smul, smul_zero])
      (fun hk => absurd (Finset.mem_univ k) hk),
    orthonormal_iff_ite.mp h.orthonormal_left k k, ite_eq_left rfl, one_smul]

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
/-- 7E.8 Suppose {lit}`s₁ ≥ ⋯ ≥ sₘ > 0` and {lit}`T v = ∑ sₖ⟨v, eₖ⟩fₖ` is a singular value
decomposition. (a) {lit}`f₁, …, fₘ` is an orthonormal basis of {lit}`range T`, i.e. (being
orthonormal) spans it. -/
theorem exercise_7E_8a {m : ℕ} {T : V →ₗ[𝕜] W} {s : Fin m → ℝ} {e : Fin m → V} {f : Fin m → W}
    (_hs : Antitone s) (h : IsSVD T s e f) :
    Submodule.span 𝕜 (Set.range f) = LinearMap.range T := by
  -- range T ⊆ span 𝕜 (Set.range f) is trivial because T is a linear comb of fi.
  -- span 𝕜 (Set.range f) ⊆ range T, because if ∑ ai fi is in the span,
  -- take v = ∑ ai / si ei, then T v = ∑ ai fi, showing that the vector is in the range of T.
  have hs0 : ∀ k, (s k : 𝕜) ≠ 0 := fun k => RCLike.ofReal_ne_zero.mpr (h.pos k).ne'
  symm
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [h.apply_eq v]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  · intro x hx
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hx
    refine ⟨∑ k, (a k / s k) • e k, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, h.apply_left, smul_smul, div_mul_cancel₀ _ (hs0 k)]

/-- 7E.8(b) {lit}`e₁, …, eₘ` is an orthonormal basis of {lit}`(null T)⟂`. -/
theorem exercise_7E_8b {m : ℕ} {T : V →ₗ[𝕜] W} {s : Fin m → ℝ} {e : Fin m → V} {f : Fin m → W}
    (hs : Antitone s) (h : IsSVD T s e f) :
    Submodule.span 𝕜 (Set.range e) = (LinearMap.ker T)ᗮ := by
  -- we know (ker T)ᗮ is the range of T∗
  -- and we can show T∗ v = ∑ si ⟪v, fi⟫ ei
  -- then this is just repeating the argument from a)
  rw [← LADR.Section_7A.range_adjoint]
  exact exercise_7E_8a hs
    ⟨h.pos, h.orthonormal_right, h.orthonormal_left, h.adjoint_apply⟩

/-- 7E.8(c) {lit}`s₁, …, sₘ` are the positive singular values of {lit}`T` (with
multiplicity). -/
theorem exercise_7E_8c {m : ℕ} {T : V →ₗ[𝕜] W} {s : Fin m → ℝ} {e : Fin m → V} {f : Fin m → W}
    (_hs : Antitone s) (h : IsSVD T s e f) :
    Multiset.filter (fun r => 0 < r) (Multiset.map (singularValues T) Finset.univ.val)
      = Multiset.map s Finset.univ.val := by
  -- T∗Tv = ∑ i, (s i) ^ 2 ⟪ei, v⟫ ei , so clearly the eigenvalues are si^2 for
  -- eigenvectors ei.
  -- to show those are all extend ei to an orthonormal basis of V
  -- and note that the remaining eigenvalues are 0, and eigenvector dim
  -- is dim V - m.
  classical
  set n := finrank 𝕜 V
  have hmn : m ≤ n := by
    simpa using h.orthonormal_left.linearIndependent.fintype_card_le_finrank
  -- extend e to an orthonormal basis b of V, with b i = e i for i < m
  let v : Fin n → V := fun i => if hi : (i : ℕ) < m then e ⟨i, hi⟩ else 0
  have hv : Orthonormal 𝕜 (Set.domRestrict {i : Fin n | (i : ℕ) < m} v) := by
    have hφ : Function.Injective
        (fun x : {i : Fin n | (i : ℕ) < m} => (⟨x.1, x.2⟩ : Fin m)) := fun x y hxy =>
      Subtype.ext (Fin.ext (Fin.mk.inj_iff.mp hxy))
    convert h.orthonormal_left.comp _ hφ using 1
    funext x
    exact dite_eq_left x.2
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [n])
  have hbe : ∀ (i : Fin n) (hi : (i : ℕ) < m), b i = e ⟨i, hi⟩ := fun i hi =>
    (hb i hi).trans (dite_eq_left hi)
  -- the remaining vectors are in null T
  have hb0 : ∀ i : Fin n, m ≤ (i : ℕ) → T (b i) = 0 := by
    intro i hi
    rw [h.apply_eq]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : (⟨k, k.2.trans_le hmn⟩ : Fin n) ≠ i := fun hk => by
      have := congrArg Fin.val hk; simp at this; omega
    rw [← hbe ⟨k, k.2.trans_le hmn⟩ k.2, b.orthonormal.2 hne, zero_smul, smul_zero]
  -- so T∗T is diagonal in b with entries s₁², …, sₘ², 0, …, 0
  let d : Fin n → ℝ := fun i => if hi : (i : ℕ) < m then s ⟨i, hi⟩ ^ 2 else 0
  have hd : ∀ i, (T∗ ∘ₗ T) (b i) = ((d i : ℝ) : 𝕜) • b i := by
    intro i
    by_cases hi : (i : ℕ) < m
    · rw [hbe i hi, h.adjComp_apply_left]
      simp [d, hi]
    · rw [LinearMap.comp_apply, hb0 i (not_lt.mp hi), map_zero]
      simp [d, hi]
  have hmul := eigenvalues_multiset_eq_of_orthonormalBases (svdBasis T)
    (fun i => singularValues T i ^ 2) (adjComp_apply_svdBasis T) b d hd
  -- taking square roots, the singular values are s₁, …, sₘ, 0, …, 0
  have hsq := congrArg (Multiset.map Real.sqrt) hmul
  simp only [Multiset.map_map, Function.comp_def, Real.sqrt_sq (singularValues_nonneg T _)] at hsq
  rw [hsq, Multiset.filter_map]
  have hg : ∀ k : Fin m, Real.sqrt (d (Fin.castLE hmn k)) = s k := fun k => by
    simp only [d, Fin.val_castLE, dite_eq_left k.2]
    exact Real.sqrt_sq (h.pos k).le
  -- and the positive ones are those with i < m
  have hfilt : Multiset.filter ((fun r => 0 < r) ∘ fun i => Real.sqrt (d i)) Finset.univ.val
      = (Finset.univ.map (Fin.castLEEmb hmn)).val := by
    rw [← Finset.filter_val]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · intro hi
      by_cases him : (i : ℕ) < m
      · exact Finset.mem_map.mpr ⟨⟨i, him⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · simp [d, him] at hi
    · intro hi
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi
      rw [Fin.castLEEmb_apply, hg]
      exact h.pos k
  rw [hfilt, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun k _ => hg k

/-- 7E.8(d) {lit}`eₖ` is an eigenvector of {lit}`T* T` with eigenvalue {lit}`sₖ²`. -/
theorem exercise_7E_8d {m : ℕ} {T : V →ₗ[𝕜] W} {s : Fin m → ℝ} {e : Fin m → V} {f : Fin m → W}
    (_hs : Antitone s) (h : IsSVD T s e f) (k : Fin m) :
    (T∗ ∘ₗ T) (e k) = ((s k) ^ 2 : 𝕜) • e k := by
  -- plug into formula above and use orthonormality of e.
  exact h.adjComp_apply_left k

/-- 7E.8(e) {lit}`T T* w = s₁²⟨w, f₁⟩f₁ + ⋯ + sₘ²⟨w, fₘ⟩fₘ`. -/
theorem exercise_7E_8e {m : ℕ} {T : V →ₗ[𝕜] W} {s : Fin m → ℝ} {e : Fin m → V} {f : Fin m → W}
    (_hs : Antitone s) (h : IsSVD T s e f) (w : W) :
    T (T∗ w) = ∑ i, ((s i) ^ 2 : 𝕜) • ⟪f i, w⟫_𝕜 • f i := by
  -- plug in T∗ formula and use orthonormality of f.
  rw [h.adjoint_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, h.apply_left, smul_comm (⟪f i, w⟫_𝕜), smul_smul, smul_smul, smul_smul, sq]

/-- 7E.9 {lit}`T` and {lit}`T*` have the same positive singular values. -/
theorem exercise_7E_9 (T : V →ₗ[𝕜] W) :
    Multiset.filter (fun r => 0 < r) (Multiset.map (singularValues T) Finset.univ.val)
      = Multiset.filter (fun r => 0 < r)
          (Multiset.map (singularValues T∗) Finset.univ.val) := by
  -- take SVD of T
  -- signular values of T∗ are the nonzero singular values of TT*
  -- we cna use explicit SVD formulas to plug in and get
  -- TT∗ = ∑ sₖ² ⟪·, fₖ⟫ fₖ  -- so eigenvalues are sₖ² for eigenvectors fₖ
  -- thus non-singular values of T∗ are the same
  have h := isSVD_svd T
  have hs : Antitone fun k : Fin (finrank 𝕜 (LinearMap.range T)) =>
      singularValues T (Fin.castLE (LinearMap.finrank_range_le T) k) :=
    fun _ _ hab => singularValues_antitone T (Fin.le_def.mpr (Fin.le_def.mp hab))
  rw [exercise_7E_8c hs h,
    exercise_7E_8c hs ⟨h.pos, h.orthonormal_right, h.orthonormal_left, h.adjoint_apply⟩]

/-- For injective {lit}`T` every singular value is positive (7.68(a)). -/
theorem filter_pos_singularValues_of_injective (T : V →ₗ[𝕜] W) (hT : Function.Injective T) :
    Multiset.filter (fun r => 0 < r) (Multiset.map (singularValues T) Finset.univ.val)
      = Multiset.map (singularValues T) Finset.univ.val := by
  refine Multiset.filter_eq_self.mpr fun r hr => ?_
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hr
  exact lt_of_le_of_ne (singularValues_nonneg T i)
    (Ne.symm ((injective_iff_singularValues_ne_zero T).mp hT i))

/-- 7E.10 If {lit}`T` is invertible with singular values {lit}`s₁, …, sₙ`, then {lit}`T⁻¹`
has singular values {lit}`1/sₙ, …, 1/s₁` (compared as multisets, which absorbs the
reordering). -/
theorem exercise_7E_10 (T : V ≃ₗ[𝕜] W) :
    Multiset.map (singularValues (T.symm : W →ₗ[𝕜] V)) Finset.univ.val
      = Multiset.map (fun i => (singularValues (T : V →ₗ[𝕜] W) i)⁻¹) Finset.univ.val := by
  -- if T is invertible, T⁻¹ matches T†, we have formula for T† and by ex8c
  -- the singular values are 1/sₖ for the singular values sₖ of T
  have h := isSVD_svd (T : V →ₗ[𝕜] W)
  set s := fun k : Fin (finrank 𝕜 (LinearMap.range (T : V →ₗ[𝕜] W))) =>
    singularValues (T : V →ₗ[𝕜] W) (Fin.castLE (LinearMap.finrank_range_le _) k)
  have hs : Antitone s :=
    fun _ _ hab => singularValues_antitone _ (Fin.le_def.mpr (Fin.le_def.mp hab))
  -- T⁻¹ = T† has the SVD T⁻¹ w = ∑ sₖ⁻¹ ⟨w, fₖ⟩ eₖ (7.78), listed in reverse to be decreasing
  have hinv : IsSVD (T.symm : W →ₗ[𝕜] V) (fun k => (s k)⁻¹)
      (fun k => svdImage (T : V →ₗ[𝕜] W) (Fin.castLE (LinearMap.finrank_range_le _) k))
      (fun k => svdBasis (T : V →ₗ[𝕜] W) (Fin.castLE (LinearMap.finrank_range_le _) k)) :=
    ⟨fun k => inv_pos.mpr (h.pos k), h.orthonormal_right, h.orthonormal_left, fun w => by
      rw [← LADR.Section_6C.pinv_eq_symm, h.pinv_apply]
      simp only [RCLike.ofReal_inv]⟩
  have hrev := hinv.reindex Fin.revPerm
  have hsrev : Antitone ((fun k => (s k)⁻¹) ∘ Fin.revPerm) := fun a b hab =>
    inv_anti₀ (h.pos _) (hs (Fin.rev_le_rev.mpr hab))
  -- all singular values of T and T⁻¹ are positive, since both are injective (7.68(a))
  rw [← filter_pos_singularValues_of_injective _ T.symm.injective, exercise_7E_8c hsrev hrev,
    ← Multiset.map_map, show Multiset.map (⇑Fin.revPerm) Finset.univ.val = Finset.univ.val from
      congrArg Finset.val (Finset.map_univ_equiv Fin.revPerm)]
  have hT := exercise_7E_8c hs h
  rw [filter_pos_singularValues_of_injective _ T.injective] at hT
  have := congrArg (Multiset.map fun r : ℝ => r⁻¹) hT
  simpa only [Multiset.map_map, Function.comp_def] using this.symm

/-- 7E.11(a) For any orthonormal basis {lit}`c` of {lit}`V`,
{lit}`∑ ‖T cⱼ‖² = ∑ sⱼ²` (the sum of squared singular values is basis
independent). -/
theorem exercise_7E_11a (T : V →ₗ[𝕜] W) (c : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V) :
    ∑ j, ‖T (c j)‖ ^ 2 = ∑ i, (singularValues T i) ^ 2 := by
  -- by previous exercise this quantity is same for all othronormal basis
  -- switch from c to ei from the SVD
  -- then ∑ j ‖T ej‖² = ∑ j ‖s_j f_j‖² = ∑ j |s_j|² = ∑ j sj^2 (since real)
  rw [LADR.Section_7A.exercise_7A_5 T c (stdOrthonormalBasis 𝕜 W),
    ← LADR.Section_7A.exercise_7A_5 T (svdBasis T) (stdOrthonormalBasis 𝕜 W)]
  simp_rw [norm_image_svdBasis]

/-- For positive {lit}`T`, the singular values of {lit}`√T` are the square roots of those of
{lit}`T`, stated with squares. Both sides are read off an orthonormal eigenbasis
{lit}`T bᵢ = λᵢ bᵢ`: {lit}`(√T)* √T = T`, so the {lit}`s(√T)²` are the {lit}`λᵢ`; and by
7E.7(a) the {lit}`s(T)` are the {lit}`|λᵢ| = λᵢ`. -/
theorem singularValues_sqrt_sq (T : V →ₗ[𝕜] V) (hT : T.IsPositive) :
    Multiset.map (fun i => singularValues (LADR.Section_7C.sqrt T) i ^ 2) Finset.univ.val
      = Multiset.map (singularValues T) Finset.univ.val := by
  classical
  obtain ⟨m, b, μ, hb⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors T hT.isSymmetric
  have hS := LADR.Section_7C.sqrt_isPositive hT
  have hadj : (LADR.Section_7C.sqrt T)∗ ∘ₗ LADR.Section_7C.sqrt T = T := by
    rw [hS.isSymmetric.adjoint_eq, LADR.Section_7C.sqrt_comp_sqrt hT]
  have h1 := eigenvalues_multiset_eq_of_orthonormalBases (S := T)
    (svdBasis (LADR.Section_7C.sqrt T)) (fun i => singularValues (LADR.Section_7C.sqrt T) i ^ 2)
    (fun i => hadj ▸ adjComp_apply_svdBasis _ i) b μ hb
  have h2 := singularValues_eq_norm_eigenvalues T
    ((LinearMap.isSymmetric_iff_isSelfAdjoint T).mp hT.isSymmetric).isStarNormal b _ hb
    (fun i => (μ i : 𝕜)) fun ν => (finrank_eigenspace_of_orthonormalBasis b _ hb ν).symm
  rw [h1, h2]
  refine Multiset.map_congr rfl fun i _ => ?_
  have hμ : 0 ≤ μ i := RCLike.ofReal_nonneg.mp (LADR.Section_7C.eigenvalue_nonneg hT
    (Module.End.hasEigenvalue_of_hasEigenvector
      (LADR.Section_7B.hasEigenvector_of_orthonormalBasis _ (hb i))))
  rw [RCLike.norm_ofReal, abs_of_nonneg hμ]

/-- 7E.11(b) If {lit}`W = V` and {lit}`T` is positive, then
{lit}`∑ ⟨T vⱼ, vⱼ⟩ = ∑ sⱼ`. -/
theorem exercise_7E_11b (T : V →ₗ[𝕜] V) (hT : T.IsPositive)
    (c : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V) :
    ∑ j, ⟪c j, T (c j)⟫_𝕜 = ((∑ i, singularValues T i : ℝ) : 𝕜) := by
  -- since T is positive, T = √T * √T
  -- and ⟪T v, v⟫ = ⟪√T * √T v, v⟫ = ⟪√T v, √T v⟫ = ‖√T v‖²
  -- apply a), to get that the quantiy is sum of squares of the singular values of √T
  -- show in lemma that sqrt T has singular values which are the square roots of those of T
  have hS := LADR.Section_7C.sqrt_isPositive hT
  have h : ∀ j, ⟪c j, T (c j)⟫_𝕜 = ((‖LADR.Section_7C.sqrt T (c j)‖ ^ 2 : ℝ) : 𝕜) := by
    intro j
    rw [show T (c j) = LADR.Section_7C.sqrt T (LADR.Section_7C.sqrt T (c j)) from
      (LinearMap.congr_fun (LADR.Section_7C.sqrt_comp_sqrt hT) (c j)).symm, ← hS.isSymmetric,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  simp_rw [h]
  rw [← RCLike.ofReal_sum, exercise_7E_11a, Finset.sum_eq_multiset_sum,
    Finset.sum_eq_multiset_sum, singularValues_sqrt_sq T hT]

/-- The answer to 7E.12(a). -/
-- T = (0 1; 0 0), T∗ = (0 0; 1 0), so T∗T = (0 0; 0 1) and T has singular values 1 and 0
-- but T² = (0 0; 0 0) has singular values 0 and 0, which are not the squares of 1 and 0
noncomputable def T_7E_12a : EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  Matrix.toEuclideanLin !![0, 1; 0, 0]

/-- 7E.12(a) An operator whose {lit}`T²` has singular values other than the squares of
those of {lit}`T`. -/
theorem exercise_7E_12a :
    Multiset.map (singularValues (T_7E_12a (𝕜 := 𝕜) ∘ₗ T_7E_12a)) Finset.univ.val ≠
      Multiset.map (fun i => singularValues (T_7E_12a (𝕜 := 𝕜)) i ^ 2) Finset.univ.val := by
  -- T² = 0, so all its singular values are 0 (7E.1)
  have hT2 : T_7E_12a (𝕜 := 𝕜) ∘ₗ T_7E_12a = 0 := by
    ext z i
    fin_cases i <;> simp [T_7E_12a, Matrix.toLpLin_apply, dotProduct]
  have h0 := (exercise_7E_1 (T_7E_12a (𝕜 := 𝕜) ∘ₗ T_7E_12a)).mp hT2
  -- T∗T = (0 0; 0 1) is diagonal in the basis e₂, e₁ with entries 1, 0
  have hb : ∀ i, ((T_7E_12a (𝕜 := 𝕜))∗ ∘ₗ T_7E_12a)
      (((EuclideanSpace.basisFun (Fin 2) 𝕜).reindex (Equiv.swap 0 1)) i)
      = ((![(1 : ℝ), 0] i : ℝ) : 𝕜) •
        ((EuclideanSpace.basisFun (Fin 2) 𝕜).reindex (Equiv.swap 0 1)) i := by
    intro i
    rw [T_7E_12a, adjComp_toEuclideanLin]
    ext k
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hanti : Antitone ![(1 : ℝ), 0] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hT := ofFn_singularValues_of_orthonormalBasis _ _ _ hanti hb
  -- so 1 is a singular value of T, and 1² = 1 is not a singular value of T²
  obtain ⟨i, hi⟩ : ∃ i, singularValues (T_7E_12a (𝕜 := 𝕜)) i = 1 := by
    have h1 : (1 : ℝ) ∈ List.ofFn (singularValues (T_7E_12a (𝕜 := 𝕜))) := by
      rw [hT]; simp [List.ofFn_succ]
    exact List.mem_ofFn.mp h1
  intro h
  have hmem : (1 : ℝ) ∈ Multiset.map (fun i => singularValues (T_7E_12a (𝕜 := 𝕜)) i ^ 2)
      Finset.univ.val := Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val _, by rw [hi, one_pow]⟩
  rw [← h] at hmem
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
  rw [h0 j] at hj
  exact zero_ne_one hj

/-- 7E.12(b) For normal {lit}`T`, the singular values of {lit}`T²` are the squares of
those of {lit}`T`. -/
theorem exercise_7E_12b (T : V →ₗ[𝕜] V) (hN : IsStarNormal T) :
    Multiset.map (singularValues (T ∘ₗ T)) Finset.univ.val
      = Multiset.map (fun i => singularValues T i ^ 2) Finset.univ.val := by
  -- the singular values of T² are the square roots of the eigenvalues of (T²)∗T²
  -- since T is normal, (T²)∗T² = T∗T∗TT = T∗(TT∗)T = (T∗T)²
  -- T∗T is self-adjoint, so by the spectral theorem it has an orthonormal eigenbasis
  -- e₁, …, eₙ with T∗T eᵢ = sᵢ² eᵢ (sᵢ the singular values of T)
  -- in the same basis (T∗T)² eᵢ = sᵢ⁴ eᵢ, so the singular values of T² are √(sᵢ⁴) = sᵢ²
  have hsq : (T ∘ₗ T)∗ ∘ₗ (T ∘ₗ T) = (T∗ ∘ₗ T) ∘ₗ (T∗ ∘ₗ T) := by
    rw [LinearMap.adjoint_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc T T]
    conv_lhs => rw [(LADR.Section_7A.normal_iff_comp T).mp hN]
    simp only [LinearMap.comp_assoc]
  have hb : ∀ i, ((T ∘ₗ T)∗ ∘ₗ (T ∘ₗ T)) (svdBasis T i)
      = (((singularValues T i ^ 2) ^ 2 : ℝ) : 𝕜) • svdBasis T i := by
    intro i
    rw [hsq, LinearMap.comp_apply, adjComp_apply_svdBasis, map_smul, adjComp_apply_svdBasis,
      smul_smul, ← RCLike.ofReal_mul, ← sq]
  have hanti : Antitone fun i => (singularValues T i ^ 2) ^ 2 := fun i j hij =>
    pow_le_pow_left₀ (sq_nonneg _)
      (pow_le_pow_left₀ (singularValues_nonneg T j) (singularValues_antitone T hij) 2) 2
  have h := ofFn_singularValues_of_orthonormalBasis (T ∘ₗ T) (svdBasis T) _ hanti hb
  rw [Fin.univ_val_map, Fin.univ_val_map, h]
  simp only [Real.sqrt_sq (sq_nonneg _)]

/-- Two decreasing lists with the same entries are equal: equal singular-value multisets
mean equal singular values, index by index. -/
theorem singularValues_eq_of_multiset_eq {T₁ T₂ : V →ₗ[𝕜] W}
    (h : Multiset.map (singularValues T₁) Finset.univ.val
      = Multiset.map (singularValues T₂) Finset.univ.val) :
    singularValues T₁ = singularValues T₂ := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h
  exact List.ofFn_injective (List.Perm.eq_of_pairwise' (r := (· ≥ ·))
    (List.pairwise_ofFn.mpr fun _ _ hij => singularValues_antitone T₁ hij.le)
    (List.pairwise_ofFn.mpr fun _ _ hij => singularValues_antitone T₂ hij.le) h)

/-- Nonnegative lists of the same length with the same positive entries agree: the rest are
zeros, and there are equally many of them. -/
theorem multiset_eq_of_filter_pos_eq {n : ℕ} {g₁ g₂ : Fin n → ℝ} (h₁ : ∀ i, 0 ≤ g₁ i)
    (h₂ : ∀ i, 0 ≤ g₂ i)
    (h : Multiset.filter (fun r => 0 < r) (Multiset.map g₁ Finset.univ.val)
      = Multiset.filter (fun r => 0 < r) (Multiset.map g₂ Finset.univ.val)) :
    Multiset.map g₁ Finset.univ.val = Multiset.map g₂ Finset.univ.val := by
  have hZ : ∀ g : Fin n → ℝ, (∀ i, 0 ≤ g i) →
      Multiset.filter (fun r => ¬ 0 < r) (Multiset.map g Finset.univ.val)
        = Multiset.replicate
          (n - Multiset.card (Multiset.filter (fun r => 0 < r) (Multiset.map g Finset.univ.val)))
          0 := by
    intro g hg
    refine Multiset.eq_replicate.mpr ⟨?_, fun b hb => ?_⟩
    · have := Multiset.filter_add_not (fun r : ℝ => 0 < r) (Multiset.map g Finset.univ.val)
      have hc := congrArg Multiset.card this
      rw [Multiset.card_add, Multiset.card_map, Finset.card_val, Finset.card_univ,
        Fintype.card_fin] at hc
      omega
    · obtain ⟨hb, hb0⟩ := Multiset.mem_filter.mp hb
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hb
      exact le_antisymm (not_lt.mp hb0) (hg i)
  rw [← Multiset.filter_add_not (fun r : ℝ => 0 < r) (Multiset.map g₁ Finset.univ.val),
    ← Multiset.filter_add_not (fun r : ℝ => 0 < r) (Multiset.map g₂ Finset.univ.val),
    hZ g₁ h₁, hZ g₂ h₂, h]

/-- A unitary operator preserves inner products. -/
theorem inner_map_map_of_unitary {U : V →ₗ[𝕜] V} (hU : U ∈ unitary (V →ₗ[𝕜] V)) (x y : V) :
    ⟪U x, U y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
    ((LADR.Section_7D.mem_unitary_iff_adjoint U).mp hU).1, Module.End.one_apply]

theorem orthonormal_comp_unitary {ι : Type*} {v : ι → V} (hv : Orthonormal 𝕜 v)
    {U : V →ₗ[𝕜] V} (hU : U ∈ unitary (V →ₗ[𝕜] V)) : Orthonormal 𝕜 (U ∘ v) := by
  classical
  exact orthonormal_iff_ite.mpr fun i j => by
    rw [Function.comp_apply, Function.comp_apply, inner_map_map_of_unitary hU,
      orthonormal_iff_ite.mp hv]

/-- The unitary operator sending one orthonormal basis to another. -/
theorem exists_unitary_map_basis {n : ℕ} (b b' : OrthonormalBasis (Fin n) 𝕜 V) :
    ∃ S : V →ₗ[𝕜] V, S ∈ unitary (V →ₗ[𝕜] V) ∧ ∀ i, S (b i) = b' i :=
  ⟨(b.repr.trans b'.repr.symm).toLinearIsometry.toLinearMap,
    (LADR.Section_7D.mem_unitary_iff_isometry _).mpr (b.repr.trans b'.repr.symm).isometry,
    fun i => by simp⟩

/-- Extending the normalized images {lit}`fᵢ = T eᵢ / sᵢ` ({lit}`sᵢ ≠ 0`) to an orthonormal
basis of {lit}`V`, using any index set {lit}`A` on which the {lit}`sᵢ` are nonzero. -/
theorem exists_orthonormalBasis_extending_svdImage (T : V →ₗ[𝕜] V)
    (A : Set (Fin (finrank 𝕜 V))) (hA : ∀ i ∈ A, singularValues T i ≠ 0) :
    ∃ b : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V, ∀ i ∈ A, b i = svdImage T i := by
  have hφ : Function.Injective (fun x : A => (⟨x.1, hA x.1 x.2⟩ : svdIndex T)) :=
    fun x y hxy => Subtype.ext (Subtype.mk.inj hxy)
  have hon : Orthonormal 𝕜 (A.domRestrict (svdImage T)) :=
    (svdImage_orthonormal T).comp _ hφ
  exact hon.exists_orthonormalBasis_extension_of_card_eq (by simp)

/-- 7E.13 {lit}`T₁, T₂` have the same singular values iff {lit}`T₁ = S₁ T₂ S₂` for
unitary {lit}`S₁, S₂`. -/
theorem exercise_7E_13 (T₁ T₂ : V →ₗ[𝕜] V) :
    (Multiset.map (singularValues T₁) Finset.univ.val
        = Multiset.map (singularValues T₂) Finset.univ.val) ↔
      ∃ S₁ S₂ : V →ₗ[𝕜] V, S₁ ∈ unitary (V →ₗ[𝕜] V) ∧ S₂ ∈ unitary (V →ₗ[𝕜] V) ∧
        T₁ = S₁ ∘ₗ T₂ ∘ₗ S₂ := by
  -- => do SVD for both and extend to full V and W orthonormal basis
  --    then T₁ = U S V for some unitary U, V and T₂ = U' S V' for some unitary U', V'
  --    so T₁ = U U'⁻¹ T₂ V'⁻¹ V, giving the desired decomposition with S₁ = U U'⁻¹ and S₂ = V'⁻¹ V
  --    since composition of unitary are unitary and inverses of unitary are unitary, S₁ and S₂ are unitary.
  -- <= Take SVD for T₂ = U S V (extending to full V and W orthonormal basis)
  --    plug into T₁ = S₁ T₂ S₂ = S₁ (U S V) S₂ = (S₁ U) S (V S₂)
  --    which is an SVD of T₁ with the same singular values as T₂, showing the existence of unitary S₁ and S₂.
  constructor
  · intro hm
    have hs := singularValues_eq_of_multiset_eq hm
    -- S₂ sends the SVD basis e¹ of T₁ to the SVD basis e² of T₂
    obtain ⟨S₂, hS₂, hS₂e⟩ := exists_unitary_map_basis (svdBasis T₁) (svdBasis T₂)
    -- extend the f's (sᵢ ≠ 0) to orthonormal bases, and let S₁ send one to the other
    set A := {i | singularValues T₂ i ≠ 0}
    obtain ⟨b₁, hb₁⟩ := exists_orthonormalBasis_extending_svdImage T₁ A
      (fun i hi => by rw [hs]; exact hi)
    obtain ⟨b₂, hb₂⟩ := exists_orthonormalBasis_extending_svdImage T₂ A fun i hi => hi
    obtain ⟨S₁, hS₁, hS₁b⟩ := exists_unitary_map_basis b₂ b₁
    refine ⟨S₁, S₂, hS₁, hS₂, (svdBasis T₁).toBasis.ext fun i => ?_⟩
    rw [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.comp_apply, hS₂e,
      svdBasis_image_eq, svdBasis_image_eq, map_smul, hs]
    by_cases hi : singularValues T₂ i = 0
    · rw [hi, RCLike.ofReal_zero, zero_smul, zero_smul]
    · rw [← hb₂ i hi, hS₁b, hb₁ i hi]
  · rintro ⟨S₁, S₂, hS₁, hS₂, rfl⟩
    -- an SVD of T₂ gives one of S₁ T₂ S₂ with the same numbers; compare with 7E.8(c)
    have h := isSVD_svd T₂
    have hanti : Antitone fun k : Fin (finrank 𝕜 (LinearMap.range T₂)) =>
        singularValues T₂ (Fin.castLE (LinearMap.finrank_range_le T₂) k) :=
      fun _ _ hab => singularValues_antitone T₂ (Fin.le_def.mpr (Fin.le_def.mp hab))
    have hS₂' : S₂∗ ∈ unitary (V →ₗ[𝕜] V) := by
      rw [← LinearMap.star_eq_adjoint]; exact Unitary.star_mem hS₂
    have h' : IsSVD (S₁ ∘ₗ T₂ ∘ₗ S₂) _ (S₂∗ ∘ fun k => svdBasis T₂
        (Fin.castLE (LinearMap.finrank_range_le T₂) k)) (S₁ ∘ fun k => svdImage T₂
        (Fin.castLE (LinearMap.finrank_range_le T₂) k)) :=
      ⟨h.pos, orthonormal_comp_unitary h.orthonormal_left hS₂',
        orthonormal_comp_unitary h.orthonormal_right hS₁,
        fun v => by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, h.apply_eq, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, map_smul, Function.comp_apply, Function.comp_apply,
            LinearMap.adjoint_inner_left]⟩
    exact multiset_eq_of_filter_pos_eq (singularValues_nonneg _) (singularValues_nonneg _)
      ((exercise_7E_8c hanti h').trans (exercise_7E_8c hanti h).symm)

/-- 7E.14 With {lit}`sₙ` the smallest singular value, {lit}`sₙ ‖v‖ ≤ ‖Tv‖` for all
{lit}`v`. -/
theorem exercise_7E_14 (T : V →ₗ[𝕜] W) (sₙ : ℝ)
    (hn : IsLeast (Set.range (singularValues T)) sₙ) (v : V) :
    sₙ * ‖v‖ ≤ ‖T v‖ := by
  -- normalize v to norm 1, and apply ex4.
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  obtain ⟨i, -⟩ := hn.1
  have hpos : 0 < finrank 𝕜 V := Fin.pos i
  -- 7E.4 also needs the largest singular value, which is s at index 0
  have h1 : IsGreatest (Set.range (singularValues T)) (singularValues T ⟨0, hpos⟩) :=
    ⟨⟨_, rfl⟩, by rintro _ ⟨j, rfl⟩; exact singularValues_antitone T (Fin.le_def.mpr (Nat.zero_le _))⟩
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu : ‖T (((‖v‖⁻¹ : ℝ) : 𝕜) • v)‖ ∈ {r : ℝ | ∃ u : V, ‖u‖ = 1 ∧ ‖T u‖ = r} :=
    ⟨_, by rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hv'),
      inv_mul_cancel₀ hv'.ne'], rfl⟩
  rw [exercise_7E_4 T _ sₙ h1 hn] at hu
  rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hv')] at hu
  have h := (le_inv_mul_iff₀ hv').mp hu.1
  linarith

/-- 7E.15 If {lit}`λ` is an eigenvalue of {lit}`T` then
{lit}`s₁ ≥ |λ| ≥ sₙ` (largest and smallest singular values). -/
theorem exercise_7E_15 (T : V →ₗ[𝕜] V) (s₁ sₙ : ℝ)
    (h1 : IsGreatest (Set.range (singularValues T)) s₁)
    (hn : IsLeast (Set.range (singularValues T)) sₙ)
    (μ : 𝕜) (hμ : HasEigenvalue T μ) : ‖μ‖ ≤ s₁ ∧ sₙ ≤ ‖μ‖ := by
  -- Tv = μv, normalize v and apply ex.4, to get s₁ ≥ |μ| ≥ sₙ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
  set u := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hv'), inv_mul_cancel₀ hv'.ne']
  have hTu : ‖T u‖ = ‖μ‖ := by
    rw [map_smul, hv.apply_eq_smul, smul_comm, norm_smul, hu, mul_one]
  have hmem : ‖T u‖ ∈ {r : ℝ | ∃ u : V, ‖u‖ = 1 ∧ ‖T u‖ = r} := ⟨u, hu, rfl⟩
  rw [exercise_7E_4 T s₁ sₙ h1 hn, hTu] at hmem
  exact ⟨hmem.2, hmem.1⟩

/-- 7E.16 {lit}`(T*)† = T†*`. -/
theorem exercise_7E_16 (T : V →ₗ[𝕜] W) :
    T∗† = T†∗ := by
  -- apply 7.75 twice and observe that both equal ∑_i 1/si ⟪_, ei⟫fi
  have h := isSVD_svd T
  -- T∗ w = ∑ sᵢ ⟨w, fᵢ⟩ eᵢ is an SVD of T∗, so (T∗)† v = ∑ sᵢ⁻¹ ⟨v, eᵢ⟩ fᵢ
  have hadj : IsSVD T∗ _ _ _ :=
    ⟨h.pos, h.orthonormal_right, h.orthonormal_left, h.adjoint_apply⟩
  -- T† w = ∑ sᵢ⁻¹ ⟨w, fᵢ⟩ eᵢ is an SVD of T†, so (T†)∗ v = ∑ sᵢ⁻¹ ⟨v, eᵢ⟩ fᵢ
  have hpinv : IsSVD T† (fun k => (singularValues T
      (Fin.castLE (LinearMap.finrank_range_le T) k))⁻¹) _ _ :=
    ⟨fun k => inv_pos.mpr (h.pos k), h.orthonormal_right, h.orthonormal_left, fun w => by
      rw [h.pinv_apply]; simp only [RCLike.ofReal_inv]⟩
  ext v
  rw [hadj.pinv_apply, hpinv.adjoint_apply]
  simp only [RCLike.ofReal_inv]

/-- 7E.17 {lit}`T` is self-adjoint iff {lit}`T†` is self-adjoint. -/
theorem exercise_7E_17 (T : V →ₗ[𝕜] V) :
    LinearMap.IsSymmetric T ↔ LinearMap.IsSymmetric T† := by
  -- use ex16, => T∗ = T => T† = T∗† = T†∗, so T† is also self-adjoint.
  -- <= apply to T†, since T†† = T
  have key : ∀ S : V →ₗ[𝕜] V, LinearMap.IsSymmetric S → LinearMap.IsSymmetric S† := by
    intro S hS
    rw [LinearMap.isSymmetric_iff_isSelfAdjoint, IsSelfAdjoint, LinearMap.star_eq_adjoint,
      ← exercise_7E_16, hS.adjoint_eq]
  refine ⟨key T, fun h => ?_⟩
  have := key _ h
  rwa [LADR.Section_6C.exercise_6C_23] at this

end LADR.Section_7E
