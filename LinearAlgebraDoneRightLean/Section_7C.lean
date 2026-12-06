module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.FieldTheory.Minpoly.Field
public import LinearAlgebraDoneRightLean.Section_6C
public import LinearAlgebraDoneRightLean.Section_7B
public import Mathlib.Tactic.Linter.Style
public import CompanionHelper

/-!
# Axler, *Linear Algebra Done Right* (4e) — Section 7C: Positive Operators
-/

@[expose] public section

namespace LADR.Section_7C

open scoped InnerProductSpace RealInnerProductSpace ComplexConjugate
open Module.End (HasEigenvalue)
open LADR.Section_5A (InvariantUnder)

variable {𝕜 : Type*} [RCLike 𝕜]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-! 7.34 Definition: positive operator

An operator {lit}`T ∈ ℒ(V)` is *positive* if it is self-adjoint and
{lit}`⟨Tv, v⟩ ≥ 0` for all {lit}`v`. This is mathlib's {name}`LinearMap.IsPositive`
(over a complex space the self-adjointness is automatic — 7.14). -/

omit [FiniteDimensional 𝕜 V] in
open scoped ComplexOrder in
/-- 7.34, with {lit}`⟨Tv, v⟩ ≥ 0` read as in the book: {lit}`⟨Tv, v⟩` is a nonnegative
real number ({lit}`ComplexOrder`). -/
theorem isPositive_iff_symmetric_nonneg (T : V →ₗ[𝕜] V) :
    T.IsPositive ↔ LinearMap.IsSymmetric T ∧ ∀ v, 0 ≤ ⟪T v, v⟫_𝕜 :=
  T.isPositive_iff

/-! 7.35 Example: positive operators. Axler gives three illustrations of
Definition 7.34: (a) the operator on {lit}`𝐅²` with matrix {lit}`!![2,-1;-1,1]`;
(b) an orthogonal projection {lit}`P_U` ("as you should verify"); and (c)
{lit}`T² + bT + cI` when {lit}`T` is self-adjoint and {lit}`b² < 4c` ("as shown by
the proof of 7.26"). For (a) the quadratic form is
{lit}`⟨T(w,z),(w,z)⟩ = 2|w|² - 2 Re(w̄z) + |z|² = |w - z|² + |w|² ≥ 0`. -/
open scoped Matrix ComplexOrder in
/-- 7.35(a): the operator on {lit}`ℂ²` whose matrix in the standard basis is
{lit}`!![2, -1; -1, 1]` is a positive operator, because its quadratic form equals
{lit}`|w - z|² + |w|² ≥ 0`. -/
@[avoiding Matrix.isPositive_toEuclideanLin_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
theorem toEuclideanLin_isPositive :
    (Matrix.toEuclideanLin (!![2, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℂ)).IsPositive := by
  set T := Matrix.toEuclideanLin (!![2, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℂ)
  -- T(w, z) = (2w - z, -w + z)
  have h0 : ∀ x : EuclideanSpace ℂ (Fin 2), T x 0 = 2 * x 0 - x 1 := by
    intro x; simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have h1 : ∀ x : EuclideanSpace ℂ (Fin 2), T x 1 = -x 0 + x 1 := by
    intro x; simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · -- self-adjoint: ⟨T x, y⟩ = ⟨x, T y⟩ by direct computation
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, h0, h1, map_sub, map_add,
      map_neg, map_mul, map_ofNat]
    ring
  · -- ⟨T(w,z),(w,z)⟩ = 2|w|² - 2 Re(w̄z) + |z|² = |w - z|² + |w|²
    have : RCLike.re ⟪T x, x⟫_ℂ = Complex.normSq (x 0 - x 1) + Complex.normSq (x 0) := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, h0, h1]
      simp [Complex.normSq_apply, Complex.mul_re, Complex.sub_re, Complex.sub_im]
      ring
    rw [this]
    exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

omit [FiniteDimensional 𝕜 V] in
/-- 7.35(b): the orthogonal projection {lit}`P_U` is a positive operator —
{lit}`P_U` is self-adjoint (6C.19) and {lit}`⟨P_U v, v⟩ = ⟨P_U v, P_U v⟩ = ‖P_U v‖² ≥ 0`
because {lit}`P_U` is idempotent. -/
theorem starProjection_isPositive (U : Submodule 𝕜 V) [U.HasOrthogonalProjection] :
    (U.starProjection : V →ₗ[𝕜] V).IsPositive := by
  set P : V →ₗ[𝕜] V := (U.starProjection : V →ₗ[𝕜] V) with hP
  have hsymm : P.IsSymmetric := fun x y => U.inner_starProjection_left_eq_right x y
  refine ⟨hsymm, fun v => ?_⟩
  have hidem : P (P v) = P v :=
    Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem v)
  have hself : ⟪P v, v⟫_𝕜 = ⟪P v, P v⟫_𝕜 := by
    conv_lhs => rw [← hidem]
    exact hsymm (P v) v
  rw [hself, inner_self_eq_norm_sq_to_K]
  simp

omit [FiniteDimensional 𝕜 V] in
/-- 7.35(c): if {lit}`T` is self-adjoint and {lit}`b² < 4c`, then
{lit}`T² + bT + cI` is a positive operator — the positivity of the quadratic form is
exactly the step in the proof of 7.26 ({name}`LADR.Section_7B.quadratic_pos`). -/
theorem quadratic_isPositive (T : V →ₗ[𝕜] V) (hT : LinearMap.IsSymmetric T) (b c : ℝ)
    (hbc : b ^ 2 < 4 * c) :
    (T ∘ₗ T + (b : 𝕜) • T + (c : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V)).IsPositive := by
  constructor
  · intro x y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal, hT _ _]
  · intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (RCLike.pos_iff.mp (Section_7B.quadratic_pos T hT b c hbc v hv)).1.le

/-! 7.36 Definition: square root

{lit}`R` is a *square root* of {lit}`T` if {lit}`R² = T`. The notion is purely
algebraic — no inner product is involved — so we state it for an operator on any
module, which lets Example 7.37 use it on {lit}`ℂ³` with the plain (non-Euclidean)
module structure. -/

def IsSquareRoot {F : Type*} [Semiring F] {W : Type*} [AddCommMonoid W] [Module F W]
    (R T : W →ₗ[F] W) : Prop := R ∘ₗ R = T

/-- The operator {lit}`T(z₁,z₂,z₃) = (z₃,0,0)` on {lit}`ℂ³` (Example 7.37). -/
def T_7_37 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun z := ![z 2, 0, 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp

/-- The operator {lit}`R(z₁,z₂,z₃) = (z₂,z₃,0)` on {lit}`ℂ³` (Example 7.37). -/
def R_7_37 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun z := ![z 1, z 2, 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp

/-- 7.37 Example: {lit}`R` is a square root of {lit}`T` — {lit}`R² = T` (the
square-root relation of Definition 7.36, here stated directly since it is purely
algebraic and needs no inner product). -/
theorem R_7_37_sq : IsSquareRoot R_7_37 T_7_37 := by
  ext z i
  fin_cases i <;> simp [R_7_37, T_7_37]

/-! 7.38 Characterizations of positive operators

For {lit}`T ∈ ℒ(V)` the following are equivalent: (a) {lit}`T` is positive;
(b) {lit}`T` is self-adjoint and all eigenvalues of {lit}`T` are nonnegative;
(c) with respect to some orthonormal basis of {lit}`V` the matrix of {lit}`T` is
diagonal with only nonnegative numbers on the diagonal; (d) {lit}`T` has a
positive square root; (e) {lit}`T` has a self-adjoint square root; (f)
{lit}`T = R* R` for some {lit}`R ∈ ℒ(V)`.

Each implication of the cycle (a) ⟹ (b) ⟹ (c) ⟹ (d) ⟹ (e) ⟹ (f) ⟹ (a) is
proved separately below, and {lit}`tfae_isPositive` assembles them into the
equivalence. -/

/-- Condition (c) of 7.38: with respect to some orthonormal basis of {lit}`V`, the
matrix of {lit}`T` is a diagonal matrix with only nonnegative numbers on the
diagonal. -/
def HasNonnegDiagonalMatrix (T : V →ₗ[𝕜] V) : Prop :=
  ∃ (n : ℕ) (e : OrthonormalBasis (Fin n) 𝕜 V) (d : Fin n → ℝ), (∀ i, 0 ≤ d i) ∧
    LinearMap.toMatrixOrthonormal e T = Matrix.diagonal fun i => ((d i : ℝ) : 𝕜)

/-- Reading a diagonal matrix as eigenvalue equations: if the matrix of {lit}`T`
with respect to {lit}`e` is {lit}`diagonal d`, then each {lit}`e i` is an
eigenvector with eigenvalue {lit}`d i`. -/
theorem apply_eq_smul_of_toMatrixOrthonormal_eq_diagonal {n : ℕ} {T : V →ₗ[𝕜] V}
    (e : OrthonormalBasis (Fin n) 𝕜 V) {d : Fin n → 𝕜}
    (h : LinearMap.toMatrixOrthonormal e T = Matrix.diagonal d) (i : Fin n) :
    T (e i) = d i • e i := by
  have hentry : ∀ j, ⟪e j, T (e i)⟫_𝕜 = if j = i then d i else 0 := by
    intro j
    rw [← LinearMap.toMatrixOrthonormal_apply_apply e T j i, h, Matrix.diagonal_apply]
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji]
  conv_lhs => rw [← e.sum_repr' (T (e i))]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hentry j, ite_eq_right hj, zero_smul])
    (fun hi => absurd (Finset.mem_univ i) hi), hentry i, ite_eq_left rfl]

/-- The converse reading: eigenvalue equations along an orthonormal basis make the
matrix diagonal. -/
theorem toMatrixOrthonormal_eq_diagonal {n : ℕ} {T : V →ₗ[𝕜] V}
    (e : OrthonormalBasis (Fin n) 𝕜 V) {d : Fin n → 𝕜} (h : ∀ i, T (e i) = d i • e i) :
    LinearMap.toMatrixOrthonormal e T = Matrix.diagonal d := by
  ext j i
  rw [LinearMap.toMatrixOrthonormal_apply_apply, h i, inner_smul_right,
    orthonormal_iff_ite.mp e.orthonormal j i, Matrix.diagonal_apply]
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [hji]

/-- {lit}`R* R` is always a positive operator (7.38 (f) ⟹ (a)). The same proof works
for {lit}`R ∈ ℒ(V, U)` into any other finite-dimensional inner product space. -/
theorem adjoint_comp_self_isPositive {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
    [FiniteDimensional 𝕜 U] (R : V →ₗ[𝕜] U) :
    (R∗ ∘ₗ R).IsPositive := by
  constructor
  · intro x y
    simp only [LinearMap.comp_apply]
    rw [LinearMap.adjoint_inner_left, ← LinearMap.adjoint_inner_right]
  · intro x
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    rw [inner_self_eq_norm_sq_to_K]
    simp

omit [FiniteDimensional 𝕜 V] in
open scoped ComplexOrder in
/-- (a) ⟹ (b): every eigenvalue of a positive operator is a nonnegative real. -/
@[avoiding LinearMap.IsSymmetric.conj_eigenvalue_eq_self]
theorem eigenvalue_nonneg {T : V →ₗ[𝕜] V} (hT : T.IsPositive) {μ : 𝕜}
    (hμ : HasEigenvalue T μ) : 0 ≤ μ := by
  have hreal := LADR.Section_7A.eigenvalue_real T hT.isSymmetric hμ
  refine RCLike.nonneg_iff.mpr ⟨?_, RCLike.conj_eq_iff_im.mp hreal⟩
  obtain ⟨v, hTv, hv⟩ := hμ.exists_hasEigenvector
  have hmem : T v = μ • v := Module.End.mem_eigenspace_iff.mp hTv
  have hpos : 0 ≤ RCLike.re ⟪T v, v⟫_𝕜 := hT.2 v
  rw [hmem, inner_smul_left, inner_self_eq_norm_sq_to_K,
    hreal, ← RCLike.ofReal_pow, mul_comm,
    RCLike.re_ofReal_mul] at hpos
  have hvnorm : 0 < ‖v‖ ^ 2 := by positivity
  exact (mul_nonneg_iff_of_pos_left hvnorm).mp hpos

/-! 7.38 (b) ⟹ (c) The spectral theorem (7.29/7.31, here
{name}`LADR.Section_7B.exists_orthonormalBasis_eigenvectors`) turns "self-adjoint with
nonnegative eigenvalues" into a diagonal matrix with nonnegative diagonal: the matrix
with respect to an orthonormal basis of eigenvectors is diagonal, with the eigenvalues
on the diagonal. -/

open scoped ComplexOrder in
/-- (b) ⟹ (c). -/
@[avoiding LinearMap.IsSymmetric.eigenvectorBasis]
theorem hasNonnegDiagonalMatrix_of_eigenvalue_nonneg {T : V →ₗ[𝕜] V}
    (hs : T.IsSymmetric) (hev : ∀ μ : 𝕜, HasEigenvalue T μ → 0 ≤ μ) :
    HasNonnegDiagonalMatrix T := by
  obtain ⟨n, e, μ, he⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors T hs
  refine ⟨n, e, μ, fun i => ?_, toMatrixOrthonormal_eq_diagonal e he⟩
  exact RCLike.ofReal_nonneg.mp (hev _ (Module.End.hasEigenvalue_of_hasEigenvector
    (LADR.Section_7B.hasEigenvector_of_orthonormalBasis e (he i))))

/-! 7.38 (c) ⟹ (d) An operator that is diagonal with nonnegative diagonal
{lit}`λ₁, …, λₙ` in some orthonormal basis has a positive square root: the
operator {lit}`R` acting as {lit}`√λⱼ` on the {lit}`j`-th basis vector. -/

/-- (c) ⟹ (d). -/
theorem exists_positive_sqrt_of_hasNonnegDiagonalMatrix {T : V →ₗ[𝕜] V}
    (h : HasNonnegDiagonalMatrix T) :
    ∃ R : V →ₗ[𝕜] V, R.IsPositive ∧ IsSquareRoot R T := by
  obtain ⟨n, b, μ, hμnn, hdiag⟩ := h
  have hTb : ∀ i, T (b i) = ((μ i : ℝ) : 𝕜) • b i :=
    apply_eq_smul_of_toMatrixOrthonormal_eq_diagonal b hdiag
  set R := b.toBasis.constr 𝕜 (fun i => (Real.sqrt (μ i) : 𝕜) • b i) with hR
  have hRb : ∀ i, R (b i) = (Real.sqrt (μ i) : 𝕜) • b i := by
    intro i
    have h1 : R (b.toBasis i) = (Real.sqrt (μ i) : 𝕜) • b i := by
      rw [hR]; simp only [Module.Basis.constr_basis]
    rwa [OrthonormalBasis.coe_toBasis] at h1
  have hRsym : LinearMap.IsSymmetric R := by
    rw [LinearMap.isSymmetric_iff_isSelfAdjoint, isSelfAdjoint_iff, LinearMap.star_eq_adjoint,
      eq_comm, LinearMap.eq_adjoint_iff_basis b.toBasis b.toBasis]
    intro i j
    simp only [OrthonormalBasis.coe_toBasis, hRb, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal]
    rcases eq_or_ne i j with h | h
    · subst h; rfl
    · rw [b.orthonormal.2 h]; ring
  refine ⟨R, ⟨hRsym, ?_⟩, ?_⟩
  · intro x
    have hRx : R x = ∑ i, (⟪b i, x⟫_𝕜 * (Real.sqrt (μ i) : 𝕜)) • b i := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hRb, smul_smul]
    rw [hRx, sum_inner, map_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have hterm : ⟪(⟪b i, x⟫_𝕜 * (Real.sqrt (μ i) : 𝕜)) • b i, x⟫_𝕜
        = ((Real.sqrt (μ i) * ‖⟪b i, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      rw [inner_smul_left,
        show conj (⟪b i, x⟫_𝕜 * (Real.sqrt (μ i) : 𝕜)) = conj ⟪b i, x⟫_𝕜 * (Real.sqrt (μ i) : 𝕜) by
          rw [map_mul, RCLike.conj_ofReal],
        mul_right_comm, RCLike.conj_mul]
      push_cast; ring
    rw [hterm, RCLike.ofReal_re]
    positivity
  · show R ∘ₗ R = T
    apply b.toBasis.ext
    intro i
    simp only [LinearMap.comp_apply, OrthonormalBasis.coe_toBasis]
    rw [hRb, map_smul, hRb, smul_smul]
    rw [show (Real.sqrt (μ i) : 𝕜) * (Real.sqrt (μ i) : 𝕜) = ((μ i : ℝ) : 𝕜) by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hμnn i)]]
    rw [← hTb i]

/-! 7.38 The remaining two links of the cycle are immediate: a positive operator
is self-adjoint ((d) ⟹ (e)), and a self-adjoint {lit}`R` equals its own adjoint,
so {lit}`R² = R* R` ((e) ⟹ (f)). -/

/-- (e) ⟹ (f): a self-adjoint square root {lit}`R` of {lit}`T` exhibits
{lit}`T = R* R`. -/
theorem adjoint_comp_self_eq_of_isSymmetric_isSquareRoot {T R : V →ₗ[𝕜] V}
    (hR : R.IsSymmetric) (hRT : IsSquareRoot R T) : R∗ ∘ₗ R = T := by
  have hadj : R∗ = R := by
    rw [← LinearMap.star_eq_adjoint]
    exact (LinearMap.isSymmetric_iff_isSelfAdjoint R).mp hR
  rw [hadj]
  exact hRT

open scoped ComplexOrder in
/-- 7.38 Characterizations of positive operators: for {lit}`T ∈ ℒ(V)` the six
conditions (a)–(f) are equivalent, proved as the cycle
(a) ⟹ (b) ⟹ (c) ⟹ (d) ⟹ (e) ⟹ (f) ⟹ (a). -/
theorem tfae_isPositive (T : V →ₗ[𝕜] V) :
    [T.IsPositive,
      T.IsSymmetric ∧ ∀ μ : 𝕜, HasEigenvalue T μ → 0 ≤ μ,
      HasNonnegDiagonalMatrix T,
      ∃ R : V →ₗ[𝕜] V, R.IsPositive ∧ IsSquareRoot R T,
      ∃ R : V →ₗ[𝕜] V, R.IsSymmetric ∧ IsSquareRoot R T,
      ∃ R : V →ₗ[𝕜] V, R∗ ∘ₗ R = T].TFAE := by
  tfae_have 1 → 2 := fun hT => ⟨hT.isSymmetric, fun _ hμ => eigenvalue_nonneg hT hμ⟩
  tfae_have 2 → 3 := fun h =>
    hasNonnegDiagonalMatrix_of_eigenvalue_nonneg h.1 h.2
  tfae_have 3 → 4 := exists_positive_sqrt_of_hasNonnegDiagonalMatrix
  tfae_have 4 → 5 := fun ⟨R, hR, hRT⟩ => ⟨R, hR.isSymmetric, hRT⟩
  tfae_have 5 → 6 := fun ⟨R, hR, hRT⟩ =>
    ⟨R, adjoint_comp_self_eq_of_isSymmetric_isSquareRoot hR hRT⟩
  tfae_have 6 → 1 := fun ⟨R, hRT⟩ => hRT ▸ adjoint_comp_self_isPositive R
  tfae_finish

/-- 7.38 (a) ⟹ (d), the direction usually cited on its own: every positive
operator has a positive square root. -/
theorem exists_positive_sqrt {T : V →ₗ[𝕜] V} (hT : T.IsPositive) :
    ∃ R : V →ₗ[𝕜] V, R.IsPositive ∧ R ∘ₗ R = T :=
  ((tfae_isPositive T).out 1 4).mp hT

/-! 7.39 Each positive operator has a *unique* positive square root.

Key step: a positive square root {lit}`S` of {lit}`T` sends each
{lit}`c`-eigenvector {lit}`w` of {lit}`T` to {lit}`√c · w`, because writing
{lit}`w` in {lit}`S`'s orthonormal eigenbasis forces every contributing
{lit}`S`-eigenvalue {lit}`σ` to satisfy {lit}`σ² = c`. -/

@[avoiding LinearMap.IsSymmetric.eigenvectorBasis]
theorem sqrt_eigenvector {S : V →ₗ[𝕜] V} (hS : S.IsPositive) {w : V} {c : ℝ}
    (hw : (S ∘ₗ S) w = (c : 𝕜) • w) : S w = (Real.sqrt c : 𝕜) • w := by
  set hSs := hS.isSymmetric
  -- the spectral theorem: an orthonormal basis of eigenvectors of S
  obtain ⟨n, e, σ, hSe⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors S hSs
  have hσnn : ∀ i, 0 ≤ σ i := by
    intro i
    have hev : HasEigenvalue S ((σ i : ℝ) : 𝕜) := Module.End.hasEigenvalue_of_hasEigenvector
      (LADR.Section_7B.hasEigenvector_of_orthonormalBasis e (hSe i))
    exact RCLike.ofReal_nonneg.mp (eigenvalue_nonneg hS hev)
  apply e.repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
  have hSw : ⟪e i, S w⟫_𝕜 = (σ i : 𝕜) * ⟪e i, w⟫_𝕜 := by
    rw [← hSs (e i) w, hSe, inner_smul_left, RCLike.conj_ofReal]
  have hSSw : (σ i : 𝕜) ^ 2 * ⟪e i, w⟫_𝕜 = (c : 𝕜) * ⟪e i, w⟫_𝕜 := by
    have h1 : ⟪e i, (S ∘ₗ S) w⟫_𝕜 = (σ i : 𝕜) ^ 2 * ⟪e i, w⟫_𝕜 := by
      rw [LinearMap.comp_apply, ← hSs (e i) (S w), hSe, inner_smul_left, RCLike.conj_ofReal, hSw]
      ring
    rw [hw, inner_smul_right] at h1
    linear_combination -h1
  have hcoef : (σ i : 𝕜) * ⟪e i, w⟫_𝕜 = (Real.sqrt c : 𝕜) * ⟪e i, w⟫_𝕜 := by
    rcases eq_or_ne (⟪e i, w⟫_𝕜) 0 with h0 | h0
    · rw [h0, mul_zero, mul_zero]
    · have hsq : (σ i) ^ 2 = c := by
        have hz : ((σ i : 𝕜) ^ 2 - (c : 𝕜)) * ⟪e i, w⟫_𝕜 = 0 := by
          rw [sub_mul]; linear_combination hSSw
        rcases mul_eq_zero.mp hz with h | h
        · have : ((σ i) ^ 2 : 𝕜) = (c : 𝕜) := by linear_combination h
          exact_mod_cast this
        · exact absurd h h0
      rw [show Real.sqrt c = σ i by rw [← hsq, Real.sqrt_sq (hσnn i)]]
  rw [hSw, inner_smul_right, hcoef]

@[avoiding LinearMap.IsSymmetric.eigenvectorBasis]
theorem positive_sqrt_unique {T R S : V →ₗ[𝕜] V} (hR : R.IsPositive) (hRT : R ∘ₗ R = T)
    (hS : S.IsPositive) (hST : S ∘ₗ S = T) : R = S := by
  have hTs : T.IsSymmetric := by
    rw [← hRT]; intro x y
    simp only [LinearMap.comp_apply]
    rw [hR.isSymmetric, hR.isSymmetric]
  have hTpos : T.IsPositive := by
    rw [← hRT]
    refine ⟨?_, fun x => ?_⟩
    · intro x y; simp only [LinearMap.comp_apply]; rw [hR.isSymmetric, hR.isSymmetric]
    · simp only [LinearMap.comp_apply]
      rw [hR.isSymmetric (R x) x, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      positivity
  -- the spectral theorem: a basis of eigenvectors of T, on which R and S must agree
  obtain ⟨n, b, μ, hTb⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors T hTs
  have hμnn : ∀ i, 0 ≤ μ i := by
    intro i
    have hev : HasEigenvalue T ((μ i : ℝ) : 𝕜) := Module.End.hasEigenvalue_of_hasEigenvector
      (LADR.Section_7B.hasEigenvector_of_orthonormalBasis b (hTb i))
    exact RCLike.ofReal_nonneg.mp (eigenvalue_nonneg hTpos hev)
  apply b.toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis]
  have hwR : (R ∘ₗ R) (b i) = ((μ i : ℝ) : 𝕜) • b i := by rw [hRT]; exact hTb i
  have hwS : (S ∘ₗ S) (b i) = ((μ i : ℝ) : 𝕜) • b i := by rw [hST]; exact hTb i
  rw [sqrt_eigenvector hR hwR, sqrt_eigenvector hS hwS]

open Classical in
/-- 7.40 Notation {lit}`√T`: for a positive operator {lit}`T`, the unique positive square
root of {lit}`T` (which exists by 7.38 and is unique by 7.39). On operators that are not
positive it is defined to be {lit}`0`. -/
noncomputable def sqrt (T : V →ₗ[𝕜] V) : V →ₗ[𝕜] V :=
  if h : T.IsPositive then (exists_positive_sqrt h).choose else 0

/-- {lit}`√T` is positive. -/
theorem sqrt_isPositive {T : V →ₗ[𝕜] V} (hT : T.IsPositive) : (sqrt T).IsPositive := by
  rw [sqrt, dif_pos hT]
  exact (exists_positive_sqrt hT).choose_spec.1

/-- {lit}`√T √T = T`. -/
theorem sqrt_comp_sqrt {T : V →ₗ[𝕜] V} (hT : T.IsPositive) : sqrt T ∘ₗ sqrt T = T := by
  rw [sqrt, dif_pos hT]
  exact (exists_positive_sqrt hT).choose_spec.2

/-- 7.39 restated with {lit}`√T`: any positive square root of {lit}`T` is {lit}`√T`. -/
theorem eq_sqrt {T R : V →ₗ[𝕜] V} (hT : T.IsPositive) (hR : R.IsPositive) (hRT : R ∘ₗ R = T) :
    R = sqrt T :=
  positive_sqrt_unique hR hRT (sqrt_isPositive hT) (sqrt_comp_sqrt hT)

/-! 7.41 Example: square roots of positive operators

Axler works out two operators on {lit}`𝐑²` with the usual Euclidean inner
product: {lit}`S(x,y) = (x, 2y)` and {lit}`T(x,y) = (x + y, x + y)`. Both are
self-adjoint (7.42: their matrices in the standard basis, {lit}`!![1,0;0,2]` and
{lit}`!![1,1;1,1]`, equal their own transposes) and both have nonnegative
quadratic form ({lit}`x² + 2y²` and {lit}`(x + y)²`), so both are positive. Their
square roots are {lit}`√S(x,y) = (x, √2·y)` and
{lit}`√T(x,y) = ((x+y)/√2, (x+y)/√2)`; each is itself positive, so by 7.39 it
really is *the* square root denoted {lit}`√S`, {lit}`√T` in 7.40. -/

/-- The operator {lit}`S(x,y) = (x, 2y)` on {lit}`𝐑²` (Example 7.41). -/
def S_7_41 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p 0, 2 * p 1]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' a x := by ext i; fin_cases i <;> simp; ring

/-- The operator {lit}`T(x,y) = (x + y, x + y)` on {lit}`𝐑²` (Example 7.41). -/
def T_7_41 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p 0 + p 1, p 0 + p 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring

/-- {lit}`√S(x,y) = (x, √2·y)` (Example 7.41). -/
noncomputable def sqrtS_7_41 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p 0, Real.sqrt 2 * p 1]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' a x := by ext i; fin_cases i <;> simp; ring

/-- {lit}`√T(x,y) = ((x+y)/√2, (x+y)/√2)` (Example 7.41). -/
noncomputable def sqrtT_7_41 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[(p 0 + p 1) / Real.sqrt 2, (p 0 + p 1) / Real.sqrt 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring

/-- 7.42 The matrices of {lit}`S` and {lit}`T` with respect to the standard basis
of {lit}`𝐑²`: {lit}`!![1,0;0,2]` and {lit}`!![1,1;1,1]`. Each equals its own
transpose, so {lit}`S` and {lit}`T` are self-adjoint. -/
theorem matrix_7_42 :
    Matrix.toEuclideanLin (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) = S_7_41 ∧
      Matrix.toEuclideanLin (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = T_7_41 := by
  constructor <;>
    (ext p i
     fin_cases i <;>
       simp [S_7_41, T_7_41, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail])

/-- The quadratic form of {lit}`S`: {lit}`⟨S(x,y),(x,y)⟩ = x² + 2y²`. -/
theorem inner_S_7_41 (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪S_7_41 p, p⟫_ℝ = p 0 ^ 2 + 2 * p 1 ^ 2 := by
  simp [S_7_41, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The quadratic form of {lit}`T`: {lit}`⟨T(x,y),(x,y)⟩ = (x + y)²`. -/
theorem inner_T_7_41 (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪T_7_41 p, p⟫_ℝ = (p 0 + p 1) ^ 2 := by
  simp [T_7_41, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- 7.41: {lit}`S` is a positive operator. -/
theorem S_7_41_isPositive : S_7_41.IsPositive := by
  constructor
  · intro x y
    simp [S_7_41, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · intro p
    rw [inner_S_7_41, RCLike.re_to_real]
    positivity

/-- 7.41: {lit}`T` is a positive operator. -/
theorem T_7_41_isPositive : T_7_41.IsPositive := by
  constructor
  · intro x y
    simp [T_7_41, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · intro p
    rw [inner_T_7_41, RCLike.re_to_real]
    positivity

/-- 7.41 Example: {lit}`√S` is a square root of {lit}`S`, i.e. {lit}`(√S)² = S`
(using {lit}`√2 · √2 = 2`). -/
theorem sqrtS_7_41_sq : IsSquareRoot sqrtS_7_41 S_7_41 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  show sqrtS_7_41 ∘ₗ sqrtS_7_41 = S_7_41
  ext p i
  fin_cases i <;> simp [sqrtS_7_41, S_7_41, ← mul_assoc, h2]

/-- 7.41 Example: {lit}`√T` is a square root of {lit}`T`, i.e. {lit}`(√T)² = T`. -/
theorem sqrtT_7_41_sq : IsSquareRoot sqrtT_7_41 T_7_41 := by
  show sqrtT_7_41 ∘ₗ sqrtT_7_41 = T_7_41
  ext p i
  fin_cases i <;>
    (simp [sqrtT_7_41, T_7_41]; field_simp; rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring)

/-- The quadratic form of {lit}`√S`: {lit}`⟨√S(x,y),(x,y)⟩ = x² + √2·y²`. -/
theorem inner_sqrtS_7_41 (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪sqrtS_7_41 p, p⟫_ℝ = p 0 ^ 2 + Real.sqrt 2 * p 1 ^ 2 := by
  simp [sqrtS_7_41, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The quadratic form of {lit}`√T`: {lit}`⟨√T(x,y),(x,y)⟩ = (x + y)²/√2`. -/
theorem inner_sqrtT_7_41 (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪sqrtT_7_41 p, p⟫_ℝ = (p 0 + p 1) ^ 2 / Real.sqrt 2 := by
  simp [sqrtT_7_41, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- 7.41: {lit}`√S` is itself positive, so by 7.39 it is *the* positive square
root of {lit}`S`. -/
theorem sqrtS_7_41_isPositive : sqrtS_7_41.IsPositive := by
  constructor
  · intro x y
    simp [sqrtS_7_41, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · intro p
    rw [inner_sqrtS_7_41, RCLike.re_to_real]
    positivity

/-- 7.41: {lit}`√T` is itself positive, so by 7.39 it is *the* positive square
root of {lit}`T`. -/
theorem sqrtT_7_41_isPositive : sqrtT_7_41.IsPositive := by
  constructor
  · intro x y
    simp [sqrtT_7_41, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · intro p
    rw [inner_sqrtT_7_41, RCLike.re_to_real]
    positivity

/-- 7.43 If {lit}`T` is a positive operator and {lit}`⟨Tv, v⟩ = 0`, then {lit}`Tv = 0`.
Writing {lit}`T = R²` with {lit}`R` a positive (hence self-adjoint) square root
(7.36), {lit}`0 = ⟨Tv, v⟩ = ⟨R(Rv), v⟩ = ⟨Rv, Rv⟩ = ‖Rv‖²`, so {lit}`Rv = 0` and
thus {lit}`Tv = R(Rv) = 0`. -/
theorem apply_eq_zero_of_isPositive_of_inner_eq_zero {T : V →ₗ[𝕜] V} (hT : T.IsPositive)
    {v : V} (hv : ⟪T v, v⟫_𝕜 = 0) : T v = 0 := by
  obtain ⟨R, hRpos, hRT⟩ := exists_positive_sqrt hT
  have hRR : ⟪R v, R v⟫_𝕜 = 0 := by
    rw [← hv, ← hRT, LinearMap.comp_apply]; exact (hRpos.1 (R v) v).symm
  have hRv : R v = 0 := inner_self_eq_zero.mp hRR
  rw [← hRT, LinearMap.comp_apply, hRv, map_zero]

/-! # Exercises 7C -/

/-- 7C.1 If both {lit}`T` and {lit}`−T` are positive, then {lit}`T = 0`. -/
theorem exercise_7C_1 (T : V →ₗ[𝕜] V) (hT : T.IsPositive) (hnT : (-T).IsPositive) :
    T = 0 := by
  -- if λ is eigenvalue of T iff -λ is eigenvalue of -T
  -- but if both T and -T are positive, all eigenvalues must be nonnegative and nonpositive
  -- so all eigenvalues must be 0, but T is diagonalizable, so T = 0
  obtain ⟨n, e, μ, hTe⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors T hT.isSymmetric
  have hev : ∀ i, HasEigenvalue T ((μ i : ℝ) : 𝕜) := fun i =>
    Module.End.hasEigenvalue_of_hasEigenvector
      (LADR.Section_7B.hasEigenvector_of_orthonormalBasis e (hTe i))
  have hnev : ∀ i, HasEigenvalue (-T) ((-μ i : ℝ) : 𝕜) := by
    intro i
    have hne : (-T) (e i) = ((-μ i : ℝ) : 𝕜) • e i := by
      rw [LinearMap.neg_apply, hTe i, RCLike.ofReal_neg, neg_smul]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (LADR.Section_7B.hasEigenvector_of_orthonormalBasis e hne)
  have hμ0 : ∀ i, μ i = 0 := by
    intro i
    have h1 := RCLike.ofReal_nonneg.mp (eigenvalue_nonneg hT (hev i))
    have h2 := RCLike.ofReal_nonneg.mp (eigenvalue_nonneg hnT (hnev i))
    linarith
  apply e.toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hTe i, hμ0 i, RCLike.ofReal_zero, zero_smul, LinearMap.zero_apply]

/-- Mathlib writes the quadratic form {lit}`⟨Ax, x⟩` of a matrix as {lit}`star x ⬝ᵥ A x`,
where {lit}`star x` is the vector of complex conjugates; this unfolds it to
{lit}`∑ conj(xᵢ) (Ax)ᵢ`, the form Axler uses. -/
theorem conj_dotProduct {ι : Type*} [Fintype ι] (x v : ι → 𝕜) :
    star x ⬝ᵥ v = ∑ i, conj (x i) * v i := by
  simp [dotProduct, RCLike.star_def]

open scoped Matrix ComplexOrder in
/-- 7C.2 The operator on {lit}`𝔽⁴` with matrix
{lit}`[[2,−1,0,0],[−1,2,−1,0],[0,−1,2,−1],[0,0,−1,2]]` is an invertible positive
operator. -/
theorem exercise_7C_2 :
    (Matrix.toEuclideanLin (Matrix.of ![![2, -1, 0, 0], ![-1, 2, -1, 0], ![0, -1, 2, -1], ![0, 0, -1, 2]] :
      Matrix (Fin 4) (Fin 4) 𝕜)).IsPositive ∧
      Function.Bijective (Matrix.toEuclideanLin (Matrix.of ![![2, -1, 0, 0], ![-1, 2, -1, 0], ![0, -1, 2, -1], ![0, 0, -1, 2]] :
      Matrix (Fin 4) (Fin 4) 𝕜)) := by
  -- the matrix is positive definite; that gives positivity and injectivity
  suffices hA : (Matrix.of ![![2, -1, 0, 0], ![-1, 2, -1, 0], ![0, -1, 2, -1], ![0, 0, -1, 2]] :
      Matrix (Fin 4) (Fin 4) 𝕜).PosDef by
    refine ⟨Matrix.isPositive_toEuclideanLin_iff.mpr hA.posSemidef, ?_⟩
    have hinj : Function.Injective (Matrix.toEuclideanLin (Matrix.of ![![2, -1, 0, 0], ![-1, 2, -1, 0], ![0, -1, 2, -1], ![0, 0, -1, 2]] :
      Matrix (Fin 4) (Fin 4) 𝕜)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra h0
      have h := hA.dotProduct_mulVec_pos (x := WithLp.ofLp x)
        (fun h => h0 (by simpa using congrArg (WithLp.toLp 2) h))
      have hx' : (Matrix.of ![![2, -1, 0, 0], ![-1, 2, -1, 0], ![0, -1, 2, -1], ![0, 0, -1, 2]] :
      Matrix (Fin 4) (Fin 4) 𝕜) *ᵥ WithLp.ofLp x = 0 := by
        simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hx
      rw [hx', dotProduct_zero] at h
      exact lt_irrefl 0 h
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  intro x hx
  -- ⟪Tx, x⟫ = ⟪(2 * x0 - x1, -x0 + 2 * x1 - x2, -x1 + 2 * x2 - x3, -x2 + 2 * x3), x⟫
  -- = (2 * |x0|^2 - x̄0 * x1) + (- x̄1 * x0 + 2 * |x1|^2 - x̄1 * x2) + ...
  -- (clear that each |xi|^2 appears only once with positive coefficient
  -- and for each i < 4, x̄i * x(i+1) and x̄(i+1) * xi appear with negative coefficients
  -- so enough to show that 2 *(|x0|^2 + |x1|^2 + |x2|^2 + |x3|^2 - Re(x̄0 x1 + x̄1 x2 + x̄2 x3))
  -- is always positive (non-negative for positive T, and if > 0 for every nonzero x,
  -- then invertible)
  -- but notice = |x0 - x1|^2 + |x1 - x2|^2 + |x2 - x3|^2 + |x3|^2 + |x0|^2,
  rw [conj_dotProduct]
  have hQ : ∑ i, conj (x i) * (Matrix.of ![![2, -1, 0, 0], ![-1, 2, -1, 0], ![0, -1, 2, -1],
      ![0, 0, -1, 2]] : Matrix (Fin 4) (Fin 4) 𝕜).mulVec x i =
      ((‖x 0 - x 1‖ ^ 2 + ‖x 1 - x 2‖ ^ 2 + ‖x 2 - x 3‖ ^ 2 + ‖x 3‖ ^ 2 + ‖x 0‖ ^ 2 : ℝ) : 𝕜) := by
    push_cast
    simp only [← RCLike.conj_mul, map_sub]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [hQ, RCLike.ofReal_pos]
  -- which is always positive for nonzero x, nonnegative because it is a sum of squares
  refine lt_of_le_of_ne (by positivity) fun hz => hx ?_
  -- and if zero, it will force all xi to be zero, showing invertibility.
  have hz0 := sq_nonneg ‖x 0 - x 1‖
  have hz1 := sq_nonneg ‖x 1 - x 2‖
  have hz2 := sq_nonneg ‖x 2 - x 3‖
  have hz3 := sq_nonneg ‖x 3‖
  have hz4 := sq_nonneg ‖x 0‖
  have e0 : x 0 = x 1 := by
    have : ‖x 0 - x 1‖ ^ 2 = 0 := by linarith
    simpa [sub_eq_zero] using this
  have e1 : x 1 = x 2 := by
    have : ‖x 1 - x 2‖ ^ 2 = 0 := by linarith
    simpa [sub_eq_zero] using this
  have e3 : x 3 = 0 := by
    have : ‖x 3‖ ^ 2 = 0 := by linarith
    simpa using this
  have e4 : x 0 = 0 := by
    have : ‖x 0‖ ^ 2 = 0 := by linarith
    simpa using this
  ext i; fin_cases i
  · exact e4
  · simp [← e0, e4]
  · simp [← e1, ← e0, e4]
  · exact e3

open scoped Matrix ComplexOrder in
/-- 7C.3 The operator on {lit}`𝔽ⁿ` whose matrix is all {lit}`1`s is a positive
operator. -/
theorem exercise_7C_3 {n : ℕ} :
    (Matrix.toEuclideanLin (Matrix.of (fun _ _ => 1) : Matrix (Fin n) (Fin n) 𝕜)).IsPositive := by
  rw [Matrix.isPositive_toEuclideanLin_iff]
  -- ⟪Tx, x⟫ = ⟪∑ xi (1, ..., 1), x⟫ = ∑ xi * conj (∑ xj) = |∑ xi|^2 ≥ 0
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j; simp
  · intro x
    have hTx : (Matrix.of (fun _ _ => 1) : Matrix (Fin n) (Fin n) 𝕜).mulVec x =
        fun _ => ∑ j, x j := by
      ext i; simp [Matrix.mulVec, dotProduct]
    have : ∑ i, conj (x i) * (∑ j, x j) = ((‖∑ i, x i‖ ^ 2 : ℝ) : 𝕜) := by
      rw [← Finset.sum_mul, ← map_sum, RCLike.conj_mul]; push_cast; rfl
    rw [hTx, conj_dotProduct, this, RCLike.ofReal_nonneg]
    positivity

open scoped Matrix ComplexOrder in
/-- 7C.4 For {lit}`n > 1` there is an {lit}`n×n` matrix {lit}`A = A*` with all entries
positive whose operator on {lit}`𝔽ⁿ` is not positive. -/
theorem exercise_7C_4 {n : ℕ} (hn : 1 < n) :
    ∃ A : Matrix (Fin n) (Fin n) 𝕜,
      (∀ i j, 0 < A i j) ∧ Aᴴ = A ∧ ¬ (Matrix.toEuclideanLin A).IsPositive := by
  simp only [Matrix.isPositive_toEuclideanLin_iff]
  -- in 2x2 this is equivalent to saying ax^2 + bxy + cy^2 can't be negative if a,b,c are > 0
  -- which can clearly happen for say x^2 + 100xy + y^2, taking x = 1, y = -1
  -- so we can construct that matrix ([1 50; 50 1])
  -- for larger n we can pad the rest with 1s, and still use the witness vector (1, -1, 0, ... 0)
  -- making the rest of the entries irrelevant for the negativity.
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, hn⟩
  -- the entries (0,1) and (1,0) are exactly those with i + j = 1
  refine ⟨Matrix.of fun i j => if i.val + j.val = 1 then 50 else 1, ?_, ?_, ?_⟩
  · intro i j
    simp only [Matrix.of_apply]
    split_ifs <;> norm_num
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, add_comm (j : ℕ)]
    split_ifs <;> simp
  · intro hA
    -- ⟪A(1, -1, 0, ..., 0), (1, -1, 0, ..., 0)⟫ = 1 - 50 - 50 + 1 = -98 < 0
    have h := hA.dotProduct_mulVec_nonneg (Pi.single i0 1 - Pi.single i1 1)
    simp [Matrix.mulVec_sub, Matrix.mulVec_single, dotProduct_sub, i0, i1] at h
    norm_num at h

open scoped ComplexOrder in
/-- 7C.5 A self-adjoint {lit}`T` is positive iff for every orthonormal basis, all
diagonal entries of its matrix {lit}`ℳ(T, (e₁, …, eₙ))` are nonnegative. -/
theorem exercise_7C_5 (T : V →ₗ[𝕜] V) (hT : LinearMap.IsSymmetric T) :
    T.IsPositive ↔ ∀ (n : ℕ) (e : OrthonormalBasis (Fin n) 𝕜 V) (i : Fin n),
      0 ≤ LinearMap.toMatrixOrthonormal e T i i := by
  -- => if T is positive, and ei is some orthonormal basis
  --    ⟪T (e i), e i⟫ = ⟨ith column of T as matrix in ei, ith basis vector⟩
  --    = i-th diagonal entry, thus by definition it must be nonnegative.
  constructor
  · intro hpos n e i
    rw [LinearMap.toMatrixOrthonormal_apply_apply, ← hT]
    exact hpos.inner_nonneg_left (e i)
  -- <= If the map is self-adjoint by the spectral theorem
  --    it has an orthonormal basis of eigenvectors that diagonalizes T
  intro h
  refine ⟨hT, fun v => ?_⟩
  obtain ⟨n, e, μ, he⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors T hT
  --    by assumption those entries are ≥ 0, thus ⟨T ei, ei⟩ = λ_i = Aii ≥ 0
  have hμ : ∀ i, 0 ≤ μ i := by
    intro i
    have := h n e i
    rwa [toMatrixOrthonormal_eq_diagonal e he, Matrix.diagonal_apply_eq,
      RCLike.ofReal_nonneg] at this
  --    Then v = ∑ ai ei, so ⟪T v, v⟫ = ⟪∑ λi ai ei, ∑ ai ei⟫ = ∑ λi |ai|^2 ≥ 0
  set a : Fin n → 𝕜 := fun i => ⟪e i, v⟫_𝕜
  have hv : v = ∑ i, a i • e i := (e.sum_repr' v).symm
  have hTv : T v = ∑ i, ((μ i : ℝ) : 𝕜) • a i • e i := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, he, smul_comm (a _)]
  have hQ : ⟪T v, v⟫_𝕜 = ((∑ i, μ i * ‖a i‖ ^ 2 : ℝ) : 𝕜) := by
    conv_lhs => rw [hTv, hv]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.conj_ofReal, ← RCLike.mul_conj]
    ring
  --    which is ≥ 0, proving positivity.
  rw [hQ, RCLike.ofReal_re]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (sq_nonneg _)

omit [FiniteDimensional 𝕜 V] in
/-- 7C.6 The sum of two positive operators is positive. -/
theorem exercise_7C_6 (S T : V →ₗ[𝕜] V) (hS : S.IsPositive) (hT : T.IsPositive) :
    (S + T).IsPositive := by
  -- 1) if S and T and self-adjoint, ⟪ (S + T) v, w⟫ = ⟪S v, w⟫ + ⟪T v, w⟫ = ⟪v, S w⟫ + ⟪v, T w⟫ = ⟪v, (S + T) w⟫
  -- so S + T is also self-adjoint.
  refine ⟨fun v w => ?_, fun v => ?_⟩
  · rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right,
      hS.isSymmetric, hT.isSymmetric]
  -- 2) ⟪S + T v, v⟫ = ⟪S v, v⟫ + ⟪T v, v⟫, which is ≥ 0 since both S and T are positive.
  · rw [LinearMap.add_apply, inner_add_left, map_add]
    exact add_nonneg (hS.2 v) (hT.2 v)

open scoped ComplexOrder in
/-- A strict version of 7C.5: a positive operator {lit}`T` is invertible iff for every
orthonormal basis, all diagonal entries of its matrix {lit}`ℳ(T, (e₁, …, eₙ))` are
strictly positive. -/
theorem bijective_iff_diagonal_pos (T : V →ₗ[𝕜] V) (hT : T.IsPositive) :
    Function.Bijective T ↔ ∀ (n : ℕ) (e : OrthonormalBasis (Fin n) 𝕜 V) (i : Fin n),
      0 < LinearMap.toMatrixOrthonormal e T i i := by
  constructor
  -- => for positive T, ⟪T v, v⟫ ≥ 0, and we can show that ⟪T v, v⟫ > 0 for v ≠ 0
  --    since T is invertible, T v ≠ 0, and T = R* R for some R, so ⟪T v, v⟫ = ⟪R v, R v⟫ = ‖R v‖² > 0
  --    since T v ≠ 0, R v ≠ 0 as well.
  · intro hbij
    obtain ⟨R, hRT⟩ := ((tfae_isPositive T).out 1 6).mp hT
    have hpos : ∀ v, v ≠ 0 → 0 < ⟪T v, v⟫_𝕜 := by
      intro v hv
      have hTv : T v ≠ 0 := fun h0 => hv (hbij.1 (h0.trans (map_zero T).symm))
      have hRv : R v ≠ 0 := fun h0 => hTv (by rw [← hRT, LinearMap.comp_apply, h0, map_zero])
      rw [← hRT, LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, RCLike.ofReal_pos]
      exact pow_pos (norm_pos_iff.mpr hRv) 2
    --    finally in any orthonormal basis, diag entry is ⟪T e_i, e_i⟫, and we showed it is > 0 for each basis vector e_i.
    intro n e i
    rw [LinearMap.toMatrixOrthonormal_apply_apply, ← hT.isSymmetric]
    exact hpos (e i) (e.orthonormal.ne_zero i)
  -- <= again by spectral theorem pick the orthonormal basis that diagonalizes T, then all diagonal entries are positive
  · intro h
    obtain ⟨n, e, μ, he⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors T hT.isSymmetric
    have hμ : ∀ i, μ i ≠ 0 := by
      intro i
      have := h n e i
      rw [toMatrixOrthonormal_eq_diagonal e he, Matrix.diagonal_apply_eq,
        RCLike.ofReal_pos] at this
      exact this.ne'
    --    since diag > 0, T is invertible (can explicly construct the inverse using 1/diag entries)
    set Tinv := e.toBasis.constr 𝕜 (fun i => ((μ i : ℝ) : 𝕜)⁻¹ • e i)
    have hTinv : ∀ i, Tinv (e i) = ((μ i : ℝ) : 𝕜)⁻¹ • e i := fun i => by
      simp [Tinv]
    have hμ' : ∀ i, ((μ i : ℝ) : 𝕜) ≠ 0 := fun i => RCLike.ofReal_ne_zero.mpr (hμ i)
    have hleft : Tinv ∘ₗ T = LinearMap.id := e.toBasis.ext fun i => by
      simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.id_apply, he,
        map_smul, hTinv, smul_smul, mul_inv_cancel₀ (hμ' i), one_smul]
    have hright : T ∘ₗ Tinv = LinearMap.id := e.toBasis.ext fun i => by
      simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.id_apply, hTinv,
        map_smul, he, smul_smul, inv_mul_cancel₀ (hμ' i), one_smul]
    exact Function.bijective_iff_has_inverse.mpr
      ⟨Tinv, fun v => LinearMap.congr_fun hleft v, fun v => LinearMap.congr_fun hright v⟩

open scoped ComplexOrder in
/-- 7C.7 If {lit}`S` is an invertible positive operator and {lit}`T` is positive,
then {lit}`S + T` is invertible. -/
theorem exercise_7C_7 (S T : V →ₗ[𝕜] V) (hS : S.IsPositive) (hSinv : Function.Bijective S)
    (hT : T.IsPositive) : Function.Bijective (S + T) := by
  -- by ex6, S + T is positive too.
  -- by the lemma above, enough to show that in every orthonormal basis the S + T diag is positive.
  -- pick a basis, by ex5 and lemma, S diag is > 0 and T diag is ≥ 0, so their sum is > 0.
  rw [bijective_iff_diagonal_pos (S + T) (exercise_7C_6 S T hS hT)]
  intro n e i
  rw [map_add, Matrix.add_apply]
  exact add_pos_of_pos_of_nonneg ((bijective_iff_diagonal_pos S hS).mp hSinv n e i)
    ((exercise_7C_5 T hT.isSymmetric).mp hT n e i)

/-- 7C.8 {lit}`T` is positive iff its pseudoinverse {lit}`T†` is positive. -/
theorem exercise_7C_8 (T : V →ₗ[𝕜] V) :
    T.IsPositive ↔ T†.IsPositive := by
  -- enough to show => , for <= apply same with T† and use that (T†)† = T
  suffices h : ∀ T : V →ₗ[𝕜] V, T.IsPositive → T†.IsPositive by
    refine ⟨h T, fun hP => ?_⟩
    have := h _ hP
    rwa [LADR.Section_6C.exercise_6C_23] at this
  intro T hT
  -- if positive, there exists an orthonormal basis that diagonalizes T
  -- and diagonal values are ≥ 0. Apply 7B Ex 25, to see that
  obtain ⟨n, e, μ, he⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors T hT.isSymmetric
  have hμ : ∀ i, 0 ≤ μ i := by
    intro i
    exact RCLike.ofReal_nonneg.mp (eigenvalue_nonneg hT (Module.End.hasEigenvalue_of_hasEigenvector
      (LADR.Section_7B.hasEigenvector_of_orthonormalBasis e (he i))))
  -- in the same basis, the pseudoinverse is also diagonal with
  -- non-negative diagonal entries (λi -> 1/λi for λi ≠ 0, and 0 stays 0)
  set ν : Fin n → ℝ := fun i => if μ i = 0 then 0 else (μ i)⁻¹
  have hP : ∀ i, T† (e i) = ((ν i : ℝ) : 𝕜) • e i := by
    intro i
    rw [LADR.Section_7B.exercise_7B_25 T e _ he i]
    by_cases h0 : μ i = 0 <;> simp [ν, h0]
  have hν : ∀ i, 0 ≤ ν i := fun i => by
    simp only [ν]; split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (hμ i)
  have hdiag : HasNonnegDiagonalMatrix T† :=
    ⟨n, e, ν, hν, toMatrixOrthonormal_eq_diagonal e hP⟩
  exact ((tfae_isPositive T†).out 3 1).mp hdiag

/-- 7C.9 If {lit}`T` is positive on {lit}`V` and {lit}`S ∈ ℒ(W, V)`, then
{lit}`S* T S` is positive on {lit}`W`. -/
theorem exercise_7C_9 {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    [FiniteDimensional 𝕜 W] (T : V →ₗ[𝕜] V) (hT : T.IsPositive) (S : W →ₗ[𝕜] V) :
    (S∗ ∘ₗ T ∘ₗ S).IsPositive := by
  -- by characterization, exists R s.t. T = R ∘ₗ R, where R is positive, hence self-adjoint.
  obtain ⟨R, hR, hRT⟩ := exists_positive_sqrt hT
  have hadj : R∗ = R := by
    rw [← LinearMap.star_eq_adjoint]
    exact (LinearMap.isSymmetric_iff_isSelfAdjoint R).mp hR.isSymmetric
  -- Then S∗ T S = S∗ R R S = (R S)∗ (R S), which by characterization is positive too.
  have h : S∗ ∘ₗ T ∘ₗ S = (R ∘ₗ S)∗ ∘ₗ (R ∘ₗ S) := by
    rw [LADR.Section_7A.adjoint_comp, hadj, ← hRT]
    rfl
  rw [h]
  exact adjoint_comp_self_isPositive (R ∘ₗ S)

omit [FiniteDimensional 𝕜 V] in
/-- 7C.10 If {lit}`T` is positive, {lit}`Tv = w` and {lit}`Tw = v`, then
{lit}`v = w`. -/
theorem exercise_7C_10 (T : V →ₗ[𝕜] V) (hT : T.IsPositive) (v w : V)
    (h1 : T v = w) (h2 : T w = v) : v = w := by
  -- consider ⟪v - w, T (v - w)⟫, which is ≥ 0 by positivity,
  -- = ⟪v - w, T v - T w⟫ = ⟪v - w, w - v⟫ = -⟪v - w, v - w⟫ = -‖v - w‖² ≤ 0
  have hpos : 0 ≤ RCLike.re ⟪v - w, T (v - w)⟫_𝕜 := by
    rw [← hT.isSymmetric]; exact hT.2 (v - w)
  have hneg : ⟪v - w, T (v - w)⟫_𝕜 = -((‖v - w‖ ^ 2 : ℝ) : 𝕜) := by
    rw [map_sub, h1, h2, ← neg_sub v w, inner_neg_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_pow]
  rw [hneg, map_neg, RCLike.ofReal_re] at hpos
  -- so it can only happen if ‖v - w‖ = 0, i.e., v = w.
  have : ‖v - w‖ = 0 := by nlinarith [norm_nonneg (v - w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

omit [FiniteDimensional 𝕜 V] in
/-- 7C.11 If {lit}`T` is positive and {lit}`U` is invariant, then {lit}`T|U` is
positive. -/
theorem exercise_7C_11 (T : V →ₗ[𝕜] V) (hT : T.IsPositive) (U : Submodule 𝕜 V)
    (hU : InvariantUnder T U) : hU.restrict.IsPositive := by
  refine ⟨fun u u' => ?_, fun u => ?_⟩
  -- if T is self-adjoint, T|u is self-adjoint too (proven earlier)
  · exact LADR.Section_7B.exercise_7B_19b T hT.isSymmetric U hU u u'
  -- positive if for all u in U, ⟪T|U u, u⟫ ≥ 0, but ⟪T|U u, u⟫ = ⟪T u, u⟫, which is ≥ 0
  -- by positivity of T.
  · rw [Submodule.coe_inner, InvariantUnder.restrict_apply]
    exact hT.2 u

/-- 7C.12 If {lit}`T` is positive, then {lit}`Tᵏ` is positive for every positive
integer {lit}`k`. -/
theorem exercise_7C_12 (T : V →ₗ[𝕜] V) (hT : T.IsPositive) (k : ℕ) :
    (T ^ k).IsPositive := by
  -- by characterization positive, if with respect to some orthonormal basis all diag are ≥ 0
  obtain ⟨n, e, d, hd, hmat⟩ := ((tfae_isPositive T).out 1 3).mp hT
  have hTe := apply_eq_smul_of_toMatrixOrthonormal_eq_diagonal e hmat
  -- in the same basis, T^k will have diag entries ^k, so still ≥ 0.
  have hTke : ∀ i, (T ^ k) (e i) = ((d i ^ k : ℝ) : 𝕜) • e i := by
    intro i
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hTe i, smul_smul, pow_succ',
        RCLike.ofReal_mul, mul_comm]
  have hdiag : HasNonnegDiagonalMatrix (T ^ k) :=
    ⟨n, e, fun i => d i ^ k, fun i => pow_nonneg (hd i) k, toMatrixOrthonormal_eq_diagonal e hTke⟩
  exact ((tfae_isPositive (T ^ k)).out 3 1).mp hdiag

open scoped ComplexOrder in
/-- 7C.13 For self-adjoint {lit}`T` and {lit}`α ∈ ℝ`: (a) {lit}`T − αI` is positive
iff {lit}`α` is ≤ every eigenvalue; (b) {lit}`αI − T` is positive iff {lit}`α` is
≥ every eigenvalue. -/
theorem exercise_7C_13 (T : V →ₗ[𝕜] V) (hT : LinearMap.IsSymmetric T) (α : ℝ) :
    ((T - (α : 𝕜) • LinearMap.id).IsPositive ↔
        ∀ μ : 𝕜, HasEigenvalue T μ → α ≤ RCLike.re μ) ∧
      (((α : 𝕜) • LinearMap.id - T).IsPositive ↔
        ∀ μ : 𝕜, HasEigenvalue T μ → RCLike.re μ ≤ α) := by
  -- first, note that T - α I is also self-adjoint, by linearity of *, and T* =T, I* = I and conj α = α
  -- <= by spectral theorem there exists an orthonormal basis with which T is diagonal,
  -- the diag values of T in that basis are the eigenvalues, which are ≥ α by hypothesis
  -- consider T - α I in the same basis
  -- since α I is also diagonal with α on the diagonal in any basis,
  -- so T - α I is also diagonal, and if α ≤ all eigenvalues of T, then the diagonal entries of T - α I are ≥ 0,
  -- hence by 7.38 c, T - α I is positive.
  -- => use the contrapositive of above, if at least one eigenvalue of T is less than α
  -- then ⟪(T - α I) v, v⟫ = ⟪(μ - α) v, v⟫ < 0 for the corresponding eigenvector v, so T - α I is not positive.
  -- finally for the second part, we can apply the same reasoning to -T and -α.
  have shift : ∀ (S : V →ₗ[𝕜] V) (c μ : 𝕜), HasEigenvalue S μ →
      HasEigenvalue (S - c • LinearMap.id) (μ - c) := by
    intro S c μ hμ
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    simp [hv, sub_smul]
  have shift_iff : ∀ (S : V →ₗ[𝕜] V) (c ν : 𝕜),
      HasEigenvalue (S - c • LinearMap.id) ν ↔ HasEigenvalue S (ν + c) := by
    intro S c ν
    constructor
    · intro h
      have := shift _ (-c) ν h
      simpa using this
    · intro h
      have := shift S c _ h
      simpa using this
  have ha : ∀ (S : V →ₗ[𝕜] V), S.IsSymmetric → ∀ β : ℝ,
      ((S - (β : 𝕜) • LinearMap.id).IsPositive ↔
        ∀ μ : 𝕜, HasEigenvalue S μ → β ≤ RCLike.re μ) := by
    intro S hS β
    -- (S - β I)* = S* - conj β I* = S - β I by 7.5
    have hSβ : (S - (β : 𝕜) • LinearMap.id).IsSymmetric := by
      rw [LADR.Section_7A.isSymmetric_iff_adjoint_eq, sub_eq_add_neg, ← neg_smul,
        LADR.Section_7A.adjoint_add, LADR.Section_7A.adjoint_smul, LADR.Section_7A.adjoint_id,
        (LADR.Section_7A.isSymmetric_iff_adjoint_eq S).mp hS, map_neg, RCLike.conj_ofReal]
    constructor
    · intro hpos μ hμ
      have := (RCLike.nonneg_iff.mp (eigenvalue_nonneg hpos (shift S _ μ hμ))).1
      rw [map_sub, RCLike.ofReal_re] at this
      linarith
    · intro h
      have hev : ∀ ν : 𝕜, HasEigenvalue (S - (β : 𝕜) • LinearMap.id) ν →
          0 ≤ ν := by
        intro ν hν
        refine RCLike.nonneg_iff.mpr
          ⟨?_, RCLike.conj_eq_iff_im.mp (LADR.Section_7A.eigenvalue_real _ hSβ hν)⟩
        have := h _ ((shift_iff S _ ν).mp hν)
        rw [map_add, RCLike.ofReal_re] at this
        linarith
      exact ((tfae_isPositive (S - (β : 𝕜) • LinearMap.id)).out 2 1).mp (And.intro hSβ hev)
  refine ⟨ha T hT α, ?_⟩
  have hnT : (-T).IsSymmetric := fun x y => by simp [hT x y]
  have heq : (α : 𝕜) • LinearMap.id - T = -T - ((-α : ℝ) : 𝕜) • LinearMap.id := by
    rw [RCLike.ofReal_neg, neg_smul, sub_neg_eq_add, neg_add_eq_sub]
  have negev : ∀ (S : V →ₗ[𝕜] V) (μ : 𝕜), HasEigenvalue S μ → HasEigenvalue (-S) (-μ) := by
    intro S μ hμ
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    simp [hv]
  rw [heq, ha (-T) hnT (-α)]
  constructor
  · intro h μ hμ
    have := h _ (negev T μ hμ)
    rw [map_neg] at this
    linarith
  · intro h μ hμ
    have := h _ (by simpa using negev _ μ hμ)
    rw [map_neg] at this
    linarith

omit [FiniteDimensional 𝕜 V] in
open scoped ComplexOrder in
/-- 7C.14 If {lit}`T` is positive and {lit}`v₁, …, vₘ ∈ V`, then
{lit}`∑ⱼ ∑ₖ ⟨T vₖ, vⱼ⟩ ≥ 0`. -/
theorem exercise_7C_14 (T : V →ₗ[𝕜] V) (hT : T.IsPositive) {m : ℕ} (v : Fin m → V) :
    0 ≤ ∑ j, ∑ k, ⟪v j, T (v k)⟫_𝕜 := by
  -- consider v = ∑ vi, then ⟪Tv, v⟫ ≥ 0 by positivity
  have hpos := hT.inner_nonneg_left (∑ i, v i)
  -- but by linearity it expands to the double sum ⟪Tvₖ, vⱼ⟫
  have hexp : ⟪∑ i, v i, T (∑ i, v i)⟫_𝕜 = ∑ j, ∑ k, ⟪v j, T (v k)⟫_𝕜 := by
    rw [map_sum, sum_inner]
    exact Finset.sum_congr rfl fun j _ => inner_sum _ _ _
  rw [← hexp, ← hT.isSymmetric]
  exact hpos

/-- 7C.15 For self-adjoint {lit}`T` there exist positive {lit}`A, B` with
{lit}`T = A − B`, {lit}`√(T*T) = A + B`, and {lit}`AB = BA = 0`. -/
theorem exercise_7C_15 (T : V →ₗ[𝕜] V) (hT : LinearMap.IsSymmetric T) :
    ∃ A B : V →ₗ[𝕜] V, A.IsPositive ∧ B.IsPositive ∧ T = A - B ∧
      sqrt (T∗ ∘ₗ T) = A + B ∧ A ∘ₗ B = 0 ∧ B ∘ₗ A = 0 := by
  -- by spectral theorem pick a basis in which T is diagonal
  -- and we know the diagonal entries are the eigenvalues of T, which are real
  obtain ⟨n, e, μ, he⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors T hT
  -- define A the diagonal matrix with ≥ 0 diag values and 0 otherwise and
  -- -B with < 0 values and zero otherwise.
  set A := e.toBasis.constr 𝕜 (fun i => ((max (μ i) 0 : ℝ) : 𝕜) • e i)
  set B := e.toBasis.constr 𝕜 (fun i => ((max (-μ i) 0 : ℝ) : 𝕜) • e i)
  have hAe : ∀ i, A (e i) = ((max (μ i) 0 : ℝ) : 𝕜) • e i := fun i => by simp [A]
  have hBe : ∀ i, B (e i) = ((max (-μ i) 0 : ℝ) : 𝕜) • e i := fun i => by simp [B]
  -- 1) clearly both are positive (by characterization property of positive operators in the same basis)
  have hA : A.IsPositive := ((tfae_isPositive A).out 3 1).mp
    (show HasNonnegDiagonalMatrix A from ⟨n, e, fun i => max (μ i) 0,
      fun i => le_max_right _ _, toMatrixOrthonormal_eq_diagonal e hAe⟩)
  have hB : B.IsPositive := ((tfae_isPositive B).out 3 1).mp
    (show HasNonnegDiagonalMatrix B from ⟨n, e, fun i => max (-μ i) 0,
      fun i => le_max_right _ _, toMatrixOrthonormal_eq_diagonal e hBe⟩)
  -- 2) T = A + (-B) = A - B
  have hTAB : T = A - B := e.toBasis.ext fun i => by
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.sub_apply, hAe, hBe, he, ← sub_smul,
      ← RCLike.ofReal_sub]
    congr 2
    rcases le_total 0 (μ i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  -- 4) AB = BA = 0 since their diagonal support is disjoint
  have hprod : ∀ i, ((max (μ i) 0 : ℝ) : 𝕜) * ((max (-μ i) 0 : ℝ) : 𝕜) = 0 := by
    intro i
    rw [← RCLike.ofReal_mul, RCLike.ofReal_eq_zero]
    rcases le_total 0 (μ i) with h | h
    · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]
    · rw [max_eq_right h, zero_mul]
  have hAB : A ∘ₗ B = 0 := e.toBasis.ext fun i => by
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.zero_apply, hBe,
      map_smul, hAe, smul_smul, mul_comm _ ((max (μ i) 0 : ℝ) : 𝕜), hprod, zero_smul]
  have hBA : B ∘ₗ A = 0 := e.toBasis.ext fun i => by
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.zero_apply, hAe,
      map_smul, hBe, smul_smul, hprod, zero_smul]
  -- 3) A + B is positive by ex6. and (A + B)^2 = A^2 + B^2 = (A - B)^2 (by 4)
  --    = T^2 = T* T.
  --    by uniqueness of the positive square root, it is sqrt T*T
  have hsq : (A + B) ∘ₗ (A + B) = T∗ ∘ₗ T := by
    rw [(LADR.Section_7A.isSymmetric_iff_adjoint_eq T).mp hT, hTAB]
    simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.sub_comp, LinearMap.comp_sub,
      hAB, hBA]
    abel
  have hsqrt : A + B = sqrt (T∗ ∘ₗ T) :=
    eq_sqrt (adjoint_comp_self_isPositive T) (exercise_7C_6 A B hA hB) hsq
  exact ⟨A, B, hA, hB, hTAB, hsqrt.symm, hAB, hBA⟩

/-- 7C.16 For positive {lit}`T`, {lit}`null √T = null T` and
{lit}`range √T = range T`. -/
theorem exercise_7C_16 (T : V →ₗ[𝕜] V) (hT : T.IsPositive) :
    LinearMap.ker (sqrt T) = LinearMap.ker T ∧
      LinearMap.range (sqrt T) = LinearMap.range T := by
  -- by spectral theorem work in an orthonormal basis where T is diagonal with non-negative real diagonal
  obtain ⟨n, e, μ, hTe⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors T hT.isSymmetric
  have hμ : ∀ i, 0 ≤ μ i := by
    intro i
    exact RCLike.ofReal_nonneg.mp (eigenvalue_nonneg hT (Module.End.hasEigenvalue_of_hasEigenvector
      (LADR.Section_7B.hasEigenvector_of_orthonormalBasis e (hTe i))))
  -- and sqrt T is just sqrt T is just matrix of sqrts of said diagonal. This is a direct
  -- consequence of 7.39 and uniqueness.
  set R := e.toBasis.constr 𝕜 (fun i => ((Real.sqrt (μ i) : ℝ) : 𝕜) • e i)
  have hRe : ∀ i, R (e i) = ((Real.sqrt (μ i) : ℝ) : 𝕜) • e i := fun i => by simp [R]
  have hRpos : R.IsPositive := ((tfae_isPositive R).out 3 1).mp
    (show HasNonnegDiagonalMatrix R from ⟨n, e, fun i => Real.sqrt (μ i),
      fun i => Real.sqrt_nonneg _, toMatrixOrthonormal_eq_diagonal e hRe⟩)
  have hRR : R ∘ₗ R = T := e.toBasis.ext fun i => by
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, hRe, map_smul, smul_smul,
      ← RCLike.ofReal_mul, Real.mul_self_sqrt (hμ i), hTe]
  rw [← eq_sqrt hT hRpos hRR]
  -- it is easy to see in this basis that kernel and range of sqrt T and T are both
  -- spanned by eigenvectors corresponding to zero or non-zero eigenvalues, respectively.
  -- (Lean: for kernels, D v = 0 iff each coordinate ⟪eᵢ, v⟫ is 0 whenever dᵢ ≠ 0)
  have hker : ∀ (D : V →ₗ[𝕜] V), D.IsSymmetric → ∀ (d : Fin n → ℝ),
      (∀ i, D (e i) = (d i : 𝕜) • e i) → ∀ v, D v = 0 ↔ ∀ i, d i = 0 ∨ ⟪e i, v⟫_𝕜 = 0 := by
    intro D hDs d hD v
    have hc : ∀ i, ⟪e i, D v⟫_𝕜 = (d i : 𝕜) * ⟪e i, v⟫_𝕜 := fun i => by
      rw [← hDs, hD, inner_smul_left, RCLike.conj_ofReal]
    constructor
    · intro h i
      have := hc i
      rw [h, inner_zero_right] at this
      rcases mul_eq_zero.mp this.symm with h0 | h0
      · exact Or.inl (by exact_mod_cast h0)
      · exact Or.inr h0
    · intro h
      rw [← e.sum_repr' (D v)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hc i]
      rcases h i with h0 | h0 <;> simp [h0]
  have hrange : ∀ (D : V →ₗ[𝕜] V) (d : Fin n → ℝ), (∀ i, D (e i) = (d i : 𝕜) • e i) →
      LinearMap.range D = Submodule.span 𝕜 (e '' {i | d i ≠ 0}) := by
    intro D d hD
    rw [LinearMap.range_eq_map, ← e.toBasis.span_eq, Submodule.map_span]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [OrthonormalBasis.coe_toBasis, hD]
      by_cases h0 : d i = 0
      · simp [h0]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h0, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      have hne : (d i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hi
      have : e i = (d i : 𝕜)⁻¹ • D (e i) := by rw [hD, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨e i, ⟨i, OrthonormalBasis.coe_toBasis e ▸ rfl⟩, rfl⟩)
  -- since the indices of zero and non-zero eigenvalues are the same for T and sqrt T, the kernel and range coincide.
  have hzero : ∀ i, Real.sqrt (μ i) = 0 ↔ μ i = 0 := fun i => Real.sqrt_eq_zero (hμ i)
  constructor
  · ext v
    simp only [LinearMap.mem_ker]
    rw [hker R hRpos.isSymmetric _ hRe, hker T hT.isSymmetric _ hTe]
    simp only [hzero]
  · rw [hrange R _ hRe, hrange T _ hTe]
    simp only [ne_eq, hzero]

/-- 7C.17 For positive {lit}`T`, there is a real-coefficient polynomial {lit}`p` with
{lit}`√T = p(T)`. -/
theorem exercise_7C_17 (T : V →ₗ[𝕜] V) (hT : T.IsPositive) :
    ∃ p : Polynomial ℝ, sqrt T = Polynomial.aeval T (p.map (algebraMap ℝ 𝕜)) := by
  -- take an orthonormal basis of eigenvectors for T, ei with eigenvalues λi
  obtain ⟨n, e, μ, hTe⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors T hT.isSymmetric
  have hμ : ∀ i, 0 ≤ μ i := by
    intro i
    exact RCLike.ofReal_nonneg.mp (eigenvalue_nonneg hT (Module.End.hasEigenvalue_of_hasEigenvector
      (LADR.Section_7B.hasEigenvector_of_orthonormalBasis e (hTe i))))
  -- know that √T ei = √i ei, √ a polynomial p(z) that takes the finite set of λ i to √ λ i
  have hsqrte : ∀ i, sqrt T (e i) = ((Real.sqrt (μ i) : ℝ) : 𝕜) • e i := fun i =>
    sqrt_eigenvector (sqrt_isPositive hT) (by rw [sqrt_comp_sqrt hT, hTe])
  set s : Finset ℝ := Finset.univ.image μ
  set p : Polynomial ℝ := Lagrange.interpolate s id Real.sqrt
  have hp : ∀ i, p.eval (μ i) = Real.sqrt (μ i) := fun i =>
    Lagrange.eval_interpolate_at_node _ (Set.injOn_id _)
      (Finset.mem_image_of_mem μ (Finset.mem_univ i))
  refine ⟨p, (e.toBasis.ext fun i => ?_).symm⟩
  -- for each i, p(T) ei = p(λi) ei = √λi ei = √T ei
  -- and if p(T) and √T agree on the basis vectors they are the same.
  rw [OrthonormalBasis.coe_toBasis, hsqrte, Module.End.aeval_apply_of_hasEigenvector
    (LADR.Section_7B.hasEigenvector_of_orthonormalBasis e (hTe i)),
    Polynomial.eval_map_algebraMap, ← RCLike.algebraMap_eq_ofReal,
    Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, hp]

/-- 7C.18 For positive {lit}`S, T`, the product {lit}`ST` is positive iff
{lit}`S` and {lit}`T` commute. -/
theorem exercise_7C_18 (S T : V →ₗ[𝕜] V) (hS : S.IsPositive) (hT : T.IsPositive) :
    (S ∘ₗ T).IsPositive ↔ Commute S T := by
  have hSadj : S∗ = S := (LADR.Section_7A.isSymmetric_iff_adjoint_eq S).mp hS.isSymmetric
  have hTadj : T∗ = T := (LADR.Section_7A.isSymmetric_iff_adjoint_eq T).mp hT.isSymmetric
  constructor
  -- => ST positive means ST is self-adjoint, ST = (ST)* = T*S* = TS since S and T are also self-adjoint.
  · intro hST
    have h := (LADR.Section_7A.isSymmetric_iff_adjoint_eq _).mp hST.isSymmetric
    rw [LADR.Section_7A.adjoint_comp, hSadj, hTadj] at h
    exact h.symm
  -- <= first show √S and √T commute too, by ex 17 each is p(S) and q(T), hence true
  · intro hc
    -- (Lean: a polynomial in a commutes with anything that commutes with a)
    have hpoly : ∀ (a b : V →ₗ[𝕜] V), Commute a b → ∀ p : Polynomial 𝕜,
        Commute (Polynomial.aeval a p) b := by
      intro a b h p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact hp.add_left hq
      | monomial n c =>
        rw [Polynomial.aeval_monomial]
        exact (Algebra.commute_algebraMap_left c b).mul_left (h.pow_left n)
    obtain ⟨p, hp⟩ := exercise_7C_17 S hS
    obtain ⟨q, hq⟩ := exercise_7C_17 T hT
    have hST : Commute S T := hc
    replace hc : S ∘ₗ T = T ∘ₗ S := hc
    have h1 : Commute (sqrt S) T := by rw [hp]; exact hpoly S T hST _
    have h2 : Commute (sqrt S) (sqrt T) := by rw [hq]; exact (hpoly T _ h1.symm _).symm
    have hcv : ∀ w, sqrt T (sqrt S w) = sqrt S (sqrt T w) := fun w =>
      (LinearMap.congr_fun h2 w).symm
    have hRS := (sqrt_isPositive hS).isSymmetric
    have hRT := (sqrt_isPositive hT).isSymmetric
    refine ⟨?_, fun v => ?_⟩
    --    1) ST self-adjoint, since S and T are self-adjoint and commute. (ST)* = T*S* = TS = ST
    · rw [LADR.Section_7A.isSymmetric_iff_adjoint_eq, LADR.Section_7A.adjoint_comp, hSadj, hTadj]
      exact hc.symm
    --    2) then ⟪STv, v⟫ = ⟪√S √S √T √T v, v⟫ = ⟪√S √T v, √S √T v⟫ = ‖√S √T v‖² ≥ 0
    --    (using √S and √T also being positive hence self-adjoint)
    · have : ⟪(S ∘ₗ T) v, v⟫_𝕜 = ⟪sqrt S (sqrt T v), sqrt S (sqrt T v)⟫_𝕜 := by
        conv_lhs => rw [← sqrt_comp_sqrt hS, ← sqrt_comp_sqrt hT]
        simp only [LinearMap.comp_apply]
        rw [← hcv (sqrt T v), hRS, hRT, hcv]
      rw [this, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      positivity

/-- 7C.19 The identity operator on {lit}`𝔽²` has infinitely many self-adjoint
square roots. -/
theorem exercise_7C_19 :
    {R : EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2) |
      LinearMap.IsSymmetric R ∧ R ∘ₗ R = LinearMap.id}.Infinite := by
  -- algebraically - we want (a b; b c) (so symmetric) s.t. (a b; b c)² = (1 0; 0 1)
  -- so a² + b² = 1, ab + bc = 0, b² + c² = 1, so a^2 = c^2, take a = -c,
  -- so ab + bc = 0 becomes ab - ab = 0, which is satisfied for any b.
  -- so if we take a = sin θ and b = cos θ for any θ in [0, π] we get a unique R
  -- that satisfies the R² = I condition and is self-adjoint.
  -- (geometrically) these are reflections across lines through the origin in ℝ².
  -- which are also infinite and R^2 = I.
  -- (the entries are real, so the same matrices work over ℂ as well.)
  let R : ℝ → EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2) := fun θ =>
    { toFun := fun p => !₂[(Real.sin θ : 𝕜) * p 0 + (Real.cos θ : 𝕜) * p 1,
        (Real.cos θ : 𝕜) * p 0 - (Real.sin θ : 𝕜) * p 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a x => by ext i; fin_cases i <;> simp <;> ring }
  have hR : ∀ θ p, R θ p = !₂[(Real.sin θ : 𝕜) * p 0 + (Real.cos θ : 𝕜) * p 1,
      (Real.cos θ : 𝕜) * p 0 - (Real.sin θ : 𝕜) * p 1] := fun _ _ => rfl
  refine Set.infinite_of_injOn_mapsTo (f := R) (s := Set.Icc 0 Real.pi) ?_ ?_
    (Set.Icc_infinite Real.pi_pos)
  · -- distinct θ ∈ [0, π] give distinct R, already visible in b = cos θ
    intro θ₁ h₁ θ₂ h₂ h
    have := congrArg (fun S : EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2) =>
      S (EuclideanSpace.single 0 1) 1) h
    simp only [hR] at this
    simp at this
    exact Real.injOn_cos h₁ h₂ this
  · -- each R θ is symmetric with R θ² = I since sin² θ + cos² θ = 1
    intro θ _
    refine ⟨fun x y => ?_, ?_⟩
    · simp only [hR, PiLp.inner_apply, Fin.sum_univ_two]
      simp [RCLike.conj_ofReal]
      ring
    · have h : (Real.sin θ : 𝕜) ^ 2 + (Real.cos θ : 𝕜) ^ 2 = 1 := by
        exact_mod_cast Real.sin_sq_add_cos_sq θ
      ext p i
      fin_cases i
      · simp [hR]; linear_combination (p 0) * h
      · simp [hR]; linear_combination (p 1) * h

/-- 7C.20 {lit}`T` is positive iff there exist {lit}`v₁, …, vₙ` with
{lit}`⟨T eₖ, eⱼ⟩ = ⟨vₖ, vⱼ⟩` for an orthonormal basis {lit}`e` (Gram/Cholesky
characterization). -/
theorem exercise_7C_20 {n : ℕ} (T : V →ₗ[𝕜] V) (e : OrthonormalBasis (Fin n) 𝕜 V) :
    T.IsPositive ↔ ∃ v : Fin n → V, ∀ j k, ⟪e j, T (e k)⟫_𝕜 = ⟪v j, v k⟫_𝕜 := by
  -- use TFAE from chapter that positive iff exists R such that T = R* R
  -- then just note that for any orthornomal basis ⟪e j, T (e k)⟫ is the
  -- j,k entry of R* R for some R, which gives the desired vₖ.
  -- and if we take vₖ to be the k-th column of R, ⟪vⱼ, vₖ⟫
  -- is same as the j,k entry of R* R = T as desired
  have hentry : ∀ (R : V →ₗ[𝕜] V) j k, ⟪e j, (R∗ ∘ₗ R) (e k)⟫_𝕜 = ⟪R (e j), R (e k)⟫_𝕜 :=
    fun R j k => by rw [LinearMap.comp_apply, LADR.Section_7A.adjoint_inner]
  constructor
  · intro hT
    obtain ⟨R, hR⟩ := ((tfae_isPositive T).out 1 6).mp hT
    exact ⟨fun k => R (e k), fun j k => by rw [← hR, hentry]⟩
  · -- conversely, let R be the operator with R eₖ = vₖ; then T and R* R have the
    -- same matrix entries, so T = R* R is positive.
    rintro ⟨v, hv⟩
    set R := e.toBasis.constr 𝕜 v
    have hRe : ∀ k, R (e k) = v k := fun k => by simp [R]
    have hRT : R∗ ∘ₗ R = T := e.toBasis.ext fun k =>
      InnerProductSpace.ext_inner_left_basis e.toBasis fun j => by
        simp only [OrthonormalBasis.coe_toBasis]
        rw [hentry, hRe, hRe, hv]
    exact ((tfae_isPositive T).out 1 6).mpr (show ∃ R : V →ₗ[𝕜] V, R∗ ∘ₗ R = T from ⟨R, hRT⟩)

section Hilbert

open Polynomial MeasureTheory

/-- The space {lit}`P` of polynomials over {lit}`𝔽` of degree {lit}`< n`, with the
inner product {lit}`⟨p, q⟩ = ∫₀¹ conj(p(x)) q(x) dx` (a type synonym for
{lit}`degreeLT 𝔽 n`, so that the new inner product does not clash with anything). -/
def PolyL2 (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Type _ := Polynomial.degreeLT 𝕜 n

namespace PolyL2

variable {n : ℕ}

noncomputable instance : AddCommGroup (PolyL2 𝕜 n) := inferInstanceAs (AddCommGroup (degreeLT 𝕜 n))
noncomputable instance : Module 𝕜 (PolyL2 𝕜 n) := inferInstanceAs (Module 𝕜 (degreeLT 𝕜 n))
instance : FiniteDimensional 𝕜 (PolyL2 𝕜 n) :=
  inferInstanceAs (Module.Finite 𝕜 (degreeLT 𝕜 n))

/-- View an element of {lit}`P` as an element of {lit}`degreeLT 𝔽 n`. -/
def toLT (p : PolyL2 𝕜 n) : degreeLT 𝕜 n := p

/-- The underlying polynomial. -/
def poly (p : PolyL2 𝕜 n) : 𝕜[X] := (toLT p : 𝕜[X])

theorem poly_add (p q : PolyL2 𝕜 n) : poly (p + q) = poly p + poly q :=
  Submodule.coe_add (toLT p) (toLT q)
theorem poly_smul (r : 𝕜) (p : PolyL2 𝕜 n) : poly (r • p) = r • poly p :=
  Submodule.coe_smul r (toLT p)

/-- The monomial basis {lit}`1, x, …, x^(n-1)` of {lit}`P`. -/
noncomputable def mono (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Module.Basis (Fin n) 𝕜 (PolyL2 𝕜 n) :=
  degreeLT.basis 𝕜 n

theorem poly_mono (k : Fin n) : poly (mono 𝕜 n k) = X ^ (k : ℕ) := degreeLT.basis_val k

/-- {lit}`p` evaluated at a point of {lit}`[0, 1]`. -/
noncomputable def ev (p : PolyL2 𝕜 n) (x : Set.Icc (0 : ℝ) 1) : 𝕜 :=
  (poly p).eval ((x : ℝ) : 𝕜)

theorem ev_add (p q : PolyL2 𝕜 n) (x) : ev (p + q) x = ev p x + ev q x := by
  simp only [ev, poly_add, eval_add]
theorem ev_smul (r : 𝕜) (p : PolyL2 𝕜 n) (x) : ev (r • p) x = r * ev p x := by
  simp only [ev, poly_smul, eval_smul, smul_eq_mul]

theorem continuous_ev (p : PolyL2 𝕜 n) : Continuous (ev p) :=
  (poly p).continuous.comp (RCLike.continuous_ofReal.comp continuous_subtype_val)

theorem integrable_conj_mul (p q : PolyL2 𝕜 n) :
    Integrable (fun x => conj (ev p x) * ev q x) volume := by
  rw [← integrableOn_univ]
  exact ((RCLike.continuous_conj.comp (continuous_ev p)).mul
    (continuous_ev q)).continuousOn.integrableOn_compact isCompact_univ

theorem conj_mul_self (p : PolyL2 𝕜 n) (x) :
    conj (ev p x) * ev p x = ((‖ev p x‖ ^ 2 : ℝ) : 𝕜) := by
  rw [RCLike.conj_mul, RCLike.ofReal_pow]

/-- The inner product {lit}`⟨p, q⟩ = ∫₀¹ conj(p) q`. -/
@[reducible] noncomputable def core : InnerProductSpace.Core 𝕜 (PolyL2 𝕜 n) where
  inner p q := ∫ x, conj (ev p x) * ev q x
  conj_inner_symm p q := by
    rw [← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])
  re_inner_nonneg p := by
    rw [← integral_re (integrable_conj_mul p p)]
    exact integral_nonneg fun x => by
      simp only [conj_mul_self, RCLike.ofReal_re]; positivity
  add_left p q r := by
    simp only [ev_add, map_add, add_mul]
    exact integral_add (integrable_conj_mul p r) (integrable_conj_mul q r)
  smul_left p q r := by
    simp only [ev_smul, map_mul, mul_assoc]
    exact integral_const_mul _ _
  definite p hp := by
    -- ∫ ‖p‖² = 0 forces p = 0 on [0, 1], so p has infinitely many roots
    simp only [conj_mul_self, integral_ofReal, RCLike.ofReal_eq_zero] at hp
    have hnn : 0 ≤ fun x : Set.Icc (0 : ℝ) 1 => ‖ev p x‖ ^ 2 := fun x => by positivity
    have hint : Integrable (fun x : Set.Icc (0 : ℝ) 1 => ‖ev p x‖ ^ 2) volume := by
      rw [← integrableOn_univ]
      exact ((continuous_ev p).norm.pow 2).continuousOn.integrableOn_compact isCompact_univ
    have hae := (integral_eq_zero_iff_of_nonneg hnn hint).mp hp
    have hzero := (Continuous.ae_eq_iff_eq volume ((continuous_ev p).norm.pow 2)
      continuous_zero).mp hae
    have hroot : ∀ x : Set.Icc (0 : ℝ) 1, (poly p).IsRoot ((x : ℝ) : 𝕜) := fun x => by
      have := congrFun hzero x
      simpa [ev] using this
    have hpoly : poly p = 0 := Polynomial.eq_zero_of_infinite_isRoot _ <|
      ((Set.Icc_infinite (zero_lt_one' ℝ)).image
        (RCLike.ofReal_injective.injOn)).mono fun y hy => by
          obtain ⟨x, hx, rfl⟩ := hy
          exact hroot ⟨x, hx⟩
    exact Subtype.ext (hpoly.trans (Submodule.coe_zero).symm)

noncomputable instance : NormedAddCommGroup (PolyL2 𝕜 n) := core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace 𝕜 (PolyL2 𝕜 n) := InnerProductSpace.ofCore _

/-- {lit}`⟨xʲ, xᵏ⟩ = ∫₀¹ x^(j+k) dx = 1/(j+k+1)`. -/
theorem inner_mono (j k : Fin n) :
    ⟪mono 𝕜 n j, mono 𝕜 n k⟫_𝕜 = (((1 : ℝ) / ((j : ℝ) + (k : ℝ) + 1) : ℝ) : 𝕜) := by
  change ∫ x, conj (ev (mono 𝕜 n j) x) * ev (mono 𝕜 n k) x = _
  have h : ∀ x : Set.Icc (0 : ℝ) 1, conj (ev (mono 𝕜 n j) x) * ev (mono 𝕜 n k) x =
      (((x : ℝ) ^ ((j : ℕ) + (k : ℕ)) : ℝ) : 𝕜) := fun x => by
    simp [ev, poly_mono, pow_add]
  simp only [h, integral_ofReal]
  congr 1
  calc _ = ∫ x in Set.Icc (0 : ℝ) 1, x ^ ((j : ℕ) + (k : ℕ)) :=
        integral_subtype_comap measurableSet_Icc (fun y : ℝ => y ^ ((j : ℕ) + (k : ℕ)))
    _ = ∫ x in (0 : ℝ)..1, x ^ ((j : ℕ) + (k : ℕ)) := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
    _ = _ := by simp [integral_pow]

end PolyL2

end Hilbert

/-- 7C.21 If the matrix of {lit}`T` with respect to some orthonormal basis is the
{lit}`n×n` Hilbert matrix ({lit}`1/(j+k−1)` entries, 1-indexed), then {lit}`T` is a
positive invertible operator. -/
theorem exercise_7C_21 {n : ℕ} (_hn : 0 < n) (T : V →ₗ[𝕜] V)
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (hT : LinearMap.toMatrixOrthonormal e T =
      Matrix.of fun j k : Fin n => (((1 : ℝ) / ((j : ℝ) + (k : ℝ) + 1) : ℝ) : 𝕜)) :
    T.IsPositive ∧ Function.Bijective T := by
  -- Consider the space P of polynomials of degree less than n over 𝔽,
  -- with inner product ⟪f, g⟫ = ∫_0^1 f(x) conj g(x) dx
  -- we will work with the basis {1, x, x^2, ..., x^(n-1)} of P (not-ortho)
  -- let e_i be the given orthonormal basis of V
  -- and the linear map R : V → P, which on ei is defined as R ei = x^i
  -- lets think about T' = R*R which is V → V map and positive by 7.38 f
  -- since ei is orthonormal the matrix of T' = ⟪R*Rei, ej⟫ = ⟪R ei, R ej⟫ = ∫_0^1 x^(i+j) dx = 1 / (i + j + 1)
  -- so T'_ij also has the same entries as the matrix for T, so T' = T (same matrix in same basis)
  -- and hence T is positive.
  -- finally for invertibility, note that R is an isomorphism, since it maps basis to basis.
  -- if T v = 0 then ‖R v‖² = ⟪v, R*R v⟫ = 0, so R v = 0 and v = 0; hence T is injective,
  -- and injective is invertible over finite-dimensional spaces.
  -- (Lean: P is PolyL2 𝕜 n; its inner product is ∫₀¹ conj(p) q, mathlib's slot order.)
  let Req := e.toBasis.equiv (PolyL2.mono 𝕜 n) (Equiv.refl _)
  let R : V →ₗ[𝕜] PolyL2 𝕜 n := Req.toLinearMap
  have hRe : ∀ k, R (e k) = PolyL2.mono 𝕜 n k := fun k => by
    rw [← OrthonormalBasis.coe_toBasis]
    exact Module.Basis.equiv_apply _ _ _ _
  -- T and R*R have the same matrix in e
  have hRT : R∗ ∘ₗ R = T := e.toBasis.ext fun k =>
    InnerProductSpace.ext_inner_left_basis e.toBasis fun j => by
      simp only [OrthonormalBasis.coe_toBasis]
      rw [LinearMap.comp_apply, ← LADR.Section_7A.adjoint_inner, hRe, hRe, PolyL2.inner_mono,
        ← LinearMap.toMatrixOrthonormal_apply_apply, hT, Matrix.of_apply]
  have hpos : T.IsPositive := hRT ▸ adjoint_comp_self_isPositive R
  -- T v = 0 ⇒ ‖R v‖² = ⟪v, R*R v⟫ = 0 ⇒ R v = 0 ⇒ v = 0
  have hTinj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun v hv => by
    have : ⟪R v, R v⟫_𝕜 = 0 := by
      rw [LADR.Section_7A.adjoint_inner, ← LinearMap.comp_apply, hRT, hv, inner_zero_right]
    exact Req.injective (by
      change R v = R 0
      rw [inner_self_eq_zero.mp this, map_zero])
  exact ⟨hpos, hTinj, LinearMap.injective_iff_surjective.mp hTinj⟩

open scoped ComplexOrder in
/-- 7C.22 If {lit}`T` is positive, {lit}`‖u‖ = 1`, and {lit}`u` maximizes
{lit}`‖Tv‖` over unit vectors, then {lit}`u` is an eigenvector for the largest
eigenvalue. -/
theorem exercise_7C_22 (T : V →ₗ[𝕜] V) (hT : T.IsPositive) (u : V) (hu : ‖u‖ = 1)
    (hmax : ∀ v, ‖v‖ = 1 → ‖T v‖ ≤ ‖T u‖) :
    ∃ μ : 𝕜, Module.End.HasEigenvector T μ u ∧ ∀ ν : 𝕜, HasEigenvalue T ν → ν ≤ μ := by
  -- pick the orthonormal basis that diagonalizes T with diag - λi real and non-negative
  -- then assume u = ∑ ai ei and ‖u‖ = 1, thus ∑ |ai|^2 = 1
  -- T u = ∑ λi ai ei, and ‖T u‖^2 = ∑ |λi ai|^2 = ∑ λi^2 |ai|^2
  -- 1) ‖T u‖^2 ≤ λ_max^2 ∑ |ai|^2 = λ_max^2, where λ_max is the largest eigenvalue of T.
  -- 2) but ‖ei‖ = 1, and ‖T ei‖ = λi, so the maximum is attained for the eigenvector corresponding to the largest eigenvalue.
  -- 3) λmax^2 - ‖T u‖^2 = ∑ (λmax^2 - λi^2) |ai|^2, which is non-negative and
  -- vanishes only if ai = 0 for every i with λi ≠ λmax.
  -- hence u = ∑ ai ei over the i's with λi = λmax.
  -- so T u = λmax u, thus u is an eigenvector corresponding to λmax.
  -- 4) every eigenvalue ν of T is some λi (compare a nonzero coordinate of an
  -- eigenvector), so λmax is the largest eigenvalue of T.
  obtain ⟨n, e, μ, hTe⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors T hT.isSymmetric
  have hμ : ∀ i, 0 ≤ μ i := by
    intro i
    exact RCLike.ofReal_nonneg.mp (eigenvalue_nonneg hT (Module.End.hasEigenvalue_of_hasEigenvector
      (LADR.Section_7B.hasEigenvector_of_orthonormalBasis e (hTe i))))
  -- coordinates: ⟪eᵢ, T v⟫ = λᵢ ⟪eᵢ, v⟫
  have hc : ∀ v i, ⟪e i, T v⟫_𝕜 = (μ i : 𝕜) * ⟪e i, v⟫_𝕜 := fun v i => by
    rw [← hT.isSymmetric, hTe, inner_smul_left, RCLike.conj_ofReal]
  -- a vector all of whose coordinates vanish is 0
  have hzero : ∀ w : V, (∀ i, ⟪e i, w⟫_𝕜 = 0) → w = 0 := fun w hw => by
    rw [← e.sum_repr' w]; simp [hw]
  -- V ≠ 0 since ‖u‖ = 1, so there is a largest λ_max = λ_m
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exfalso
      have : u = 0 := hzero u fun i => h.elim i
      simp [this] at hu
    · exact Finset.univ_nonempty
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ μ hne
  set L := μ m
  set a := fun i => ⟪e i, u⟫_𝕜
  have hsum : ∑ i, ‖a i‖ ^ 2 = 1 := by
    rw [e.sum_sq_norm_inner_right, hu, one_pow]
  have hTu : ‖T u‖ ^ 2 = ∑ i, μ i ^ 2 * ‖a i‖ ^ 2 := by
    rw [← e.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hμ i), mul_pow]
  -- 1) ‖T u‖² ≤ λ_max²
  have hle : ‖T u‖ ^ 2 ≤ L ^ 2 := by
    rw [hTu, ← mul_one (L ^ 2), ← hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (hμ i) (hm i (Finset.mem_univ i)) 2
  -- and ‖T u‖ ≥ ‖T e_m‖ = λ_max by maximality of u
  have hge : L ^ 2 ≤ ‖T u‖ ^ 2 := by
    have h := hmax (e m) (e.orthonormal.1 m)
    rw [hTe, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hμ m), e.orthonormal.1 m,
      mul_one] at h
    exact pow_le_pow_left₀ (hμ m) h 2
  -- 3) so ∑ (λ_max² - λᵢ²)|aᵢ|² = 0 with nonneg terms: aᵢ = 0 whenever λᵢ ≠ λ_max
  have hterm : ∀ i, μ i = L ∨ a i = 0 := by
    have h0 : ∑ i, (L ^ 2 - μ i ^ 2) * ‖a i‖ ^ 2 = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, ← hTu]
      linarith
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ (L ^ 2 - μ i ^ 2) * ‖a i‖ ^ 2 := fun i _ =>
      mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hμ i) (hm i (Finset.mem_univ i)) 2))
        (by positivity)
    intro i
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 i
      (Finset.mem_univ i)) with h | h
    · left
      have : μ i ^ 2 = L ^ 2 := by linarith
      exact (pow_left_inj₀ (hμ i) (hμ m) two_ne_zero).mp this
    · right; simpa using h
  refine ⟨(L : 𝕜), ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 => by simp [h0] at hu⟩,
    fun ν hν => ?_⟩
  · -- hence T u = ∑ λᵢ aᵢ eᵢ = λ_max ∑ aᵢ eᵢ = λ_max u
    refine InnerProductSpace.ext_inner_left_basis e.toBasis fun i => ?_
    simp only [OrthonormalBasis.coe_toBasis]
    rw [hc, inner_smul_right]
    rcases hterm i with h | h
    · rw [h]
    · simp only [a] at h; rw [h, mul_zero, mul_zero]
  · -- every eigenvalue ν of T is some λᵢ (compare a nonzero coordinate of an eigenvector)
    obtain ⟨w, hw⟩ := hν.exists_hasEigenvector
    obtain ⟨i, hi⟩ : ∃ i, ⟪e i, w⟫_𝕜 ≠ 0 := by
      by_contra h
      push Not at h
      exact hw.2 (hzero w h)
    have h := hc w i
    rw [Module.End.mem_eigenspace_iff.mp hw.1, inner_smul_right] at h
    have hνi : ν = μ i := mul_right_cancel₀ hi h
    rw [hνi, RCLike.ofReal_le_ofReal]
    exact hm i (Finset.mem_univ i)

/-- 7C.23 (a) {lit}`⟨u, v⟩_T = ⟨T u, v⟩` is an inner product iff {lit}`T` is an
invertible positive operator. (Axler's {lit}`⟨T u, v⟩` is mathlib's {lit}`⟪v, T u⟫`, so
the form is {lit}`core.inner u v = ⟪u, T v⟫`.) -/
theorem exercise_7C_23a (T : V →ₗ[𝕜] V) :
    (∃ core : InnerProductSpace.Core 𝕜 V, ∀ u v : V, core.inner u v = ⟪u, T v⟫_𝕜) ↔
      (T.IsPositive ∧ Function.Bijective T) := by
  -- => ⟪T u, v⟫ = ⟪u, v⟫_T = conj ⟪v, u⟫_T = conj ⟪T v, u⟫_𝕜 = ⟪u, T v⟫_𝕜, so T is self-adjoint.
  -- semidefinite positivity: ⟪v, v⟫_T ≥ 0 for all v, directly implies T is positive.
  -- injectivity: ⟪v, v⟫_T = 0 implies v = 0, so ⟪T v, v⟫_𝕜 = 0 only if v = 0,
  -- hence T is injective there is no Tv =0 unless v = 0.
  constructor
  · rintro ⟨core, hcore⟩
    -- self-adjointness: conjugate symmetry of ⟨·,·⟩_T gives ⟨T u, v⟩ = ⟨u, T v⟩
    have hsymm : T.IsSymmetric := fun x y => by
      rw [← hcore, ← core.conj_inner_symm, hcore, inner_conj_symm]
    refine ⟨⟨hsymm, fun v => ?_⟩, ?_⟩
    · rw [hsymm, ← hcore]; exact core.re_inner_nonneg v
    · have hinj : Function.Injective T :=
        (injective_iff_map_eq_zero T).mpr fun v hv => core.definite v (by
          rw [hcore, hv, inner_zero_right])
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · -- conversely ⟨u, v⟩_T := ⟨T u, v⟩ is sesquilinear since T is linear, conjugate
    -- symmetric since T is self-adjoint, and nonnegative since T is positive.
    -- definiteness: ⟨T v, v⟩ = 0 gives T v = 0 (7.43), so v = 0 by injectivity.
    rintro ⟨hT, hbij⟩
    refine ⟨{ inner := fun u v => ⟪u, T v⟫_𝕜
              conj_inner_symm := fun x y => by
                simp only [inner_conj_symm]; exact hT.isSymmetric x y
              re_inner_nonneg := fun x => by rw [← hT.isSymmetric]; exact hT.2 x
              add_left := fun x y z => inner_add_left _ _ _
              smul_left := fun x y r => inner_smul_left _ _ _
              definite := fun x hx => hbij.1 (by
                rw [apply_eq_zero_of_isPositive_of_inner_eq_zero hT
                  (by rw [hT.isSymmetric]; exact hx), map_zero]) },
            fun _ _ => rfl⟩

/-- 7C.23 (b) Every inner product on {lit}`V` is of the form
{lit}`⟨u, v⟩_T = ⟨T u, v⟩` for some positive invertible {lit}`T`. -/
theorem exercise_7C_23b (core : InnerProductSpace.Core 𝕜 V) :
    ∃ T : V →ₗ[𝕜] V, T.IsPositive ∧ Function.Bijective T ∧
      ∀ u v : V, core.inner u v = ⟪u, T v⟫_𝕜 := by
  -- take an orthonormal basis ei of V and define T by T ei = ∑j ⟪ei, ej⟫_core ej
  -- extend linearly to all of V to get T.
  -- note that ⟪T ei, ej⟫_𝕜 = ⟪ei, ej⟫_core by definition of T
  -- exetending linearly to all of V gives us
  -- ⟪T u, v⟫_𝕜 = ⟪u, v⟫_core, and by a) T is positive and invertible.
  -- (Lean: mathlib's inner product conjugates the first slot, so the coefficients
  -- become ⟪ej, ei⟫_core; we define T u := ∑j ⟪ej, u⟫_core ej, which is that extension.)
  let e := stdOrthonormalBasis 𝕜 V
  -- ⟪·,·⟫_core is linear in its second slot (from conjugate symmetry)
  let L : V → V →ₗ[𝕜] 𝕜 := fun x =>
    { toFun := core.inner x
      map_add' := fun y z => by
        rw [← core.conj_inner_symm, core.add_left, map_add, core.conj_inner_symm,
          core.conj_inner_symm]
      map_smul' := fun r y => by
        rw [← core.conj_inner_symm, core.smul_left, map_mul, RCLike.conj_conj,
          core.conj_inner_symm]; rfl }
  let T : V →ₗ[𝕜] V :=
    { toFun := fun u => ∑ j, core.inner (e j) u • e j
      map_add' := fun x y => by
        simp only [← Finset.sum_add_distrib, ← add_smul]
        exact Finset.sum_congr rfl fun j _ => congrArg (· • e j) ((L (e j)).map_add x y)
      map_smul' := fun r x => by
        simp only [Finset.smul_sum, smul_smul, RingHom.id_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [show core.inner (e j) (r • x) = r * core.inner (e j) x from
            (L (e j)).map_smul r x] }
  have hT' : ∀ u v : V, core.inner u v = ⟪T u, v⟫_𝕜 := fun u v => by
    -- ⟪T u, v⟫ = ∑j conj⟪ej, u⟫_core ⟪ej, v⟫ = ∑j ⟪u, ej⟫_core ⟪ej, v⟫ = ⟪u, v⟫_core
    have hv : core.inner u v = ∑ j, ⟪e j, v⟫_𝕜 * core.inner u (e j) := by
      change L u v = _
      conv_lhs => rw [← e.sum_repr' v]
      simp only [map_sum, map_smul, smul_eq_mul]; rfl
    rw [hv]
    change _ = ⟪∑ j, core.inner (e j) u • e j, v⟫_𝕜
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, core.conj_inner_symm, mul_comm]
  -- T is self-adjoint by conjugate symmetry of ⟪·,·⟫_core, so ⟪T u, v⟫ = ⟪u, T v⟫
  have hT : ∀ u v : V, core.inner u v = ⟪u, T v⟫_𝕜 := fun u v => by
    rw [← inner_conj_symm, ← hT' v u, core.conj_inner_symm]
  obtain ⟨hpos, hbij⟩ := (exercise_7C_23a T).mp ⟨core, hT⟩
  exact ⟨T, hpos, hbij, hT⟩

/-- 7C.24 For positive {lit}`S, T`, {lit}`null(S + T) = null S ∩ null T`. -/
theorem exercise_7C_24 (S T : V →ₗ[𝕜] V) (hS : S.IsPositive) (hT : T.IsPositive) :
    LinearMap.ker (S + T) = LinearMap.ker S ⊓ LinearMap.ker T := by
  -- <= if S v = 0 and T v = 0, then (S + T) v = 0, so v ∈ ker (S + T)
  -- => assume (S + T)v = 0, then 0 = ⟪(S + T)v, v⟫ = ⟪S v, v⟫ + ⟪T v, v⟫
  --    but since each is ≥ 0 by positivity, it can only happen if both are 0
  -- so we get S v = 0 and T v = 0.
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_inf]
  constructor
  · intro h
    have hsum : RCLike.re ⟪S v, v⟫_𝕜 + RCLike.re ⟪T v, v⟫_𝕜 = 0 := by
      rw [← map_add, ← inner_add_left, ← LinearMap.add_apply, h, inner_zero_left, map_zero]
    have hS0 : RCLike.re ⟪S v, v⟫_𝕜 = 0 := by linarith [hS.2 v, hT.2 v]
    have hT0 : RCLike.re ⟪T v, v⟫_𝕜 = 0 := by linarith [hS.2 v, hT.2 v]
    -- ⟪S v, v⟫ is real since S is self-adjoint, so it is 0; then S v = 0 by 7.43
    have hreal : ∀ (R : V →ₗ[𝕜] V), R.IsPositive → RCLike.re ⟪R v, v⟫_𝕜 = 0 →
        R v = 0 := fun R hR h0 => apply_eq_zero_of_isPositive_of_inner_eq_zero hR (by
      rw [← hR.isSymmetric.coe_re_inner_apply_self, h0, RCLike.ofReal_zero])
    exact ⟨hreal S hS hS0, hreal T hT hT0⟩
  · rintro ⟨hSv, hTv⟩
    rw [LinearMap.add_apply, hSv, hTv, add_zero]

open LADR.Section_7A (trigSpan) in
/-- 7C.25 For the second-derivative operator {lit}`T f = f″` of Exercise 7A.31(b),
{lit}`−T` is a positive operator. -/
theorem exercise_7C_25 (n : ℕ) (T : trigSpan n →ₗ[ℝ] trigSpan n)
    (hT : ∀ f : trigSpan n, (T f : ℝ → ℝ) = deriv (deriv (f : ℝ → ℝ))) :
    (-T).IsPositive := by
  -- we showed that sin ix and cos jx form an orthogonal basis for trigSpan n
  -- (normalized: the orthonormal basis trigBasis of 7A), so it suffices to show each
  -- basis vector is an eigenvector of -T with a non-negative eigenvalue.
  -- but -T sin ix = -(-i^2 sin ix) = i^2 sin ix = (i^2) sin ix
  -- similarly, -T cos jx = -(-j^2 cos jx) = j^2 cos jx = (j^2) cos jx
  -- finally, -T 1 = -0 = 0 * 1
  -- by 7.38c, -T is diagonal with non-negative eigenvalues, hence positive.
  open LADR.Section_7A in
  let d : TrigIdx n → ℝ
    | none => 0
    | some (.inl k) => (((k : ℕ) + 1 : ℕ) : ℝ) ^ 2
    | some (.inr k) => (((k : ℕ) + 1 : ℕ) : ℝ) ^ 2
  have hd : ∀ i, 0 ≤ d i := by rintro (_ | k | k) <;> simp [d] <;> positivity
  open LADR.Section_7A in
  have hev : ∀ i : TrigIdx n, (-T) (trigVec i) = d i • trigVec i := by
    intro i
    refine Subtype.ext ?_
    simp only [LinearMap.neg_apply, Submodule.coe_neg, Submodule.coe_smul, hT]
    change -deriv (deriv (trigFun i)) = d i • trigFun i
    rcases i with _ | k | k
    · -- the constant: f″ = 0
      have : trigFun (none : TrigIdx n) = fun _ => (Real.sqrt (2 * Real.pi))⁻¹ := rfl
      rw [this, deriv_const', deriv_const']
      funext x
      simp [d]
    · -- cos: f″ = -(k+1)² f
      have h1 : deriv (trigFun (some (.inl k) : TrigIdx n)) = fun x =>
          -(((k : ℕ) + 1 : ℕ) : ℝ) * trigFun (some (.inr k) : TrigIdx n) x :=
        funext fun x => (hasDerivAt_trigFun_cos k x).deriv
      have h2 : deriv (fun x => -(((k : ℕ) + 1 : ℕ) : ℝ) *
          trigFun (some (.inr k) : TrigIdx n) x) = fun x =>
          -(((k : ℕ) + 1 : ℕ) : ℝ) * ((((k : ℕ) + 1 : ℕ) : ℝ) *
            trigFun (some (.inl k) : TrigIdx n) x) :=
        funext fun x => ((hasDerivAt_trigFun_sin k x).const_mul _).deriv
      rw [h1, h2]
      funext x
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, d]
      ring
    · -- sin: f″ = -(k+1)² f
      have h1 : deriv (trigFun (some (.inr k) : TrigIdx n)) = fun x =>
          (((k : ℕ) + 1 : ℕ) : ℝ) * trigFun (some (.inl k) : TrigIdx n) x :=
        funext fun x => (hasDerivAt_trigFun_sin k x).deriv
      have h2 : deriv (fun x => (((k : ℕ) + 1 : ℕ) : ℝ) *
          trigFun (some (.inl k) : TrigIdx n) x) = fun x =>
          (((k : ℕ) + 1 : ℕ) : ℝ) * (-(((k : ℕ) + 1 : ℕ) : ℝ) *
            trigFun (some (.inr k) : TrigIdx n) x) :=
        funext fun x => ((hasDerivAt_trigFun_cos k x).const_mul _).deriv
      rw [h1, h2]
      funext x
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, d]
      ring
  -- reindex trigBasis by Fin _ to match 7.38(c)
  open LADR.Section_7A in
  let σ := Fintype.equivFin (TrigIdx n)
  open LADR.Section_7A in
  let e := (trigBasis n).reindex σ
  have he : ∀ i, (-T) (e i) = ((d (σ.symm i) : ℝ) : ℝ) • e i := fun i => by
    simp only [e, OrthonormalBasis.reindex_apply, LADR.Section_7A.trigBasis,
      OrthonormalBasis.coe_mk]
    exact hev _
  have hdiag : HasNonnegDiagonalMatrix (-T) :=
    ⟨_, e, fun i => d (σ.symm i), fun i => hd _, toMatrixOrthonormal_eq_diagonal e he⟩
  exact ((tfae_isPositive (-T)).out 3 1).mp hdiag

end LADR.Section_7C
