module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Linter.Style
public import LinearAlgebraDoneRightLean.Section_3D
public import LinearAlgebraDoneRightLean.Section_5C
public import LinearAlgebraDoneRightLean.Section_7A
public import LinearAlgebraDoneRightLean.Section_8B
public import CompanionHelper

/-!
# Axler, *Linear Algebra Done Right* (4e) — Section 8D: Trace
-/

@[expose] public section

namespace LADR.Section_8D

open scoped InnerProductSpace LADR
open Module (finrank)
open LADR.Section_2B (IsBasis)
open LADR.Section_3C (matrixOf)
open LADR.Section_8B (eigenvalues multiplicity)

universe u

section Field

variable {F : Type*} [Field F]
  {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-! 8.47 Definition: trace of a matrix, the sum of its diagonal entries —
mathlib's {name}`Matrix.trace`. -/

/-- 8.48 Example: the trace of a {lit}`3`-by-{lit}`3` matrix. -/
example : Matrix.trace !![(3 : ℚ), -1, -2; 5, 2, -3; 1, 6, 0] = 5 := by
  simp [Matrix.trace_fin_three]; norm_num

/-- 8.49 {lit}`tr(AB) = tr(BA)` for {lit}`A` {lit}`m`-by-{lit}`n` and {lit}`B`
{lit}`n`-by-{lit}`m`, by exchanging the order of the double sum. -/
@[avoiding Matrix.trace_mul_comm]
theorem trace_mul_comm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n F)
    (B : Matrix n m F) : (A * B).trace = (B * A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

omit [FiniteDimensional F V] in
/-- 8.50 The trace of the matrix of an operator does not depend on the basis:
{lit}`A = C⁻¹BC` (3.84), so {lit}`tr A = tr(C(C⁻¹B)) = tr B` by 8.49. -/
@[avoiding LinearMap.trace_eq_matrix_trace]
theorem trace_matrixOf_eq {n : ℕ} {u v : Fin n → V} (hu : IsBasis F u) (hv : IsBasis F v)
    (T : V →ₗ[F] V) : (matrixOf hu hu T).trace = (matrixOf hv hv T).trace := by
  set C := matrixOf hu hv LinearMap.id
  have hCC : C * C⁻¹ = 1 := by
    rw [Matrix.inv_eq_left_inv (LADR.Section_3D.matrixOf_id_mul_matrixOf_id hu hv)]
    exact mul_eq_one_comm.mp (LADR.Section_3D.matrixOf_id_mul_matrixOf_id hu hv)
  rw [LADR.Section_3D.change_of_basis hu hv T _ _ C rfl rfl rfl, trace_mul_comm, ← mul_assoc,
    hCC, one_mul]

omit [FiniteDimensional F V] in
/-- 8.51 Definition: the trace of an operator is the trace of its matrix with
respect to any basis (well defined by 8.50) — mathlib's {name}`LinearMap.trace`. -/
theorem trace_eq_matrixOf_trace {n : ℕ} {v : Fin n → V} (hv : IsBasis F v) (T : V →ₗ[F] V) :
    LinearMap.trace F V T = (matrixOf hv hv T).trace :=
  LinearMap.trace_eq_matrix_trace F hv.toModuleBasis T

/-- 8.56 The trace is a linear functional on {lit}`ℒ(V)` (by definition), and
{lit}`tr(ST) = tr(TS)`: {lit}`tr ℳ(ST) = tr(ℳ(S)ℳ(T)) = tr(ℳ(T)ℳ(S)) = tr ℳ(TS)`
(3.43, 8.49). -/
@[avoiding LinearMap.trace_mul_comm]
theorem trace_comp_comm (S T : V →ₗ[F] V) :
    LinearMap.trace F V (S ∘ₗ T) = LinearMap.trace F V (T ∘ₗ S) := by
  obtain ⟨n, v, hv⟩ := LADR.Section_2B.exists_basis (F := F) (V := V)
  rw [trace_eq_matrixOf_trace hv, trace_eq_matrixOf_trace hv,
    LADR.Section_3C.matrixOf_comp, LADR.Section_3C.matrixOf_comp, trace_mul_comm]

/-- 8.57 There are no {lit}`S, T ∈ ℒ(V)` with {lit}`ST − TS = I`
({lit}`tr(ST − TS) = 0`, while {lit}`tr I = dim V`, which is nonzero in {lit}`F`
for {lit}`F = ℝ, ℂ`). -/
theorem sub_comp_comm_ne_one [Nontrivial V] (hF : (finrank F V : F) ≠ 0)
    (S T : V →ₗ[F] V) : S ∘ₗ T - T ∘ₗ S ≠ LinearMap.id := by
  intro h
  have h0 : LinearMap.trace F V (S ∘ₗ T - T ∘ₗ S) = 0 := by
    rw [map_sub, trace_comp_comm, sub_self]
  rw [h, LinearMap.trace_id] at h0
  exact hF h0

end Field

section Complex

/-- 8.52 Over {lit}`ℂ`, {lit}`tr T = d₁λ₁ + ⋯ + dₘλₘ`, the eigenvalues with
their multiplicities: in an upper-triangular matrix of {lit}`T` (5.47) each
{lit}`λₖ` appears {lit}`dₖ` times on the diagonal (8.31), and every diagonal
entry is an eigenvalue (5.41). -/
@[avoiding Matrix.trace_eq_sum_roots_charpoly]
theorem trace_eq_sum_multiplicity_mul {V : Type u} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V T = ∑ μ ∈ eigenvalues T, (multiplicity T μ : ℂ) * μ := by
  obtain ⟨n, v, hv, hA⟩ := LADR.Section_5C.exists_upperTriangular_complex T
  rw [trace_eq_matrixOf_trace hv, Matrix.trace]
  simp only [Matrix.diag]
  rw [← Finset.sum_fiberwise_of_maps_to (t := eigenvalues T)
    (g := fun k => matrixOf hv hv T k k) fun k _ => (LADR.Section_8B.mem_eigenvalues T _).mpr
      ((LADR.Section_5C.isEigenvalue_iff_diag hv T hA _).mpr ⟨k, rfl⟩)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [LADR.Section_8B.multiplicity_eq_diagonal_count T hv hA μ,
    Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2, Finset.sum_const,
    nsmul_eq_mul]

/-- 8.53 Example: {lit}`T(z₁,z₂,z₃) = (3z₁−z₂−2z₃, 3z₁+2z₂−3z₃, z₁+2z₂)` on
{lit}`ℂ³` has trace {lit}`3 + 2 + 0 = 5`. -/
example : LinearMap.trace ℂ (Fin 3 → ℂ)
    (Matrix.toLin (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3))
      !![(3 : ℂ), -1, -2; 3, 2, -3; 1, 2, 0]) = 5 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 3)), LinearMap.toMatrix_toLin]
  simp [Matrix.trace_fin_three]; norm_num

/-- 8.54 Over {lit}`ℂ`, {lit}`tr T` is the negative of the coefficient of
{lit}`zⁿ⁻¹` ({lit}`n = dim V`) in the characteristic polynomial 8.26: expand
{lit}`(z − λ₁)^{d₁} ⋯ (z − λₘ)^{dₘ}` and use 8.52. -/
@[avoiding Matrix.trace_eq_neg_charpoly_coeff]
theorem trace_eq_neg_charpoly_coeff {V : Type u} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (T : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V T = -(LADR.Section_8B.charpoly T).coeff (finrank ℂ V - 1) := by
  have hdeg := LADR.Section_8B.charpoly_natDegree T
  rw [trace_eq_sum_multiplicity_mul, ← hdeg, ← Polynomial.nextCoeff_of_natDegree_pos
    (by rw [hdeg]; exact Module.finrank_pos), LADR.Section_8B.charpoly,
    Polynomial.Monic.nextCoeff_prod _ _ fun μ _ => (Polynomial.monic_X_sub_C μ).pow _]
  simp only [(Polynomial.monic_X_sub_C _).nextCoeff_pow, Polynomial.nextCoeff_X_sub_C,
    nsmul_eq_mul, mul_neg, Finset.sum_neg_distrib, neg_neg]

end Complex

section Inner

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

omit [FiniteDimensional 𝕜 E] in
/-- 8.55 For an orthonormal basis {lit}`e₁, …, eₙ`,
{lit}`tr T = ⟨Te₁, e₁⟩ + ⋯ + ⟨Teₙ, eₙ⟩`: the {lit}`k`-th diagonal entry of
{lit}`ℳ(T, e)` is {lit}`⟨Teₖ, eₖ⟩` (6.30(a)). Axler's {lit}`⟨Teₖ, eₖ⟩` is
{lit}`⟪eₖ, T eₖ⟫` in mathlib's slot order. -/
@[avoiding LinearMap.trace_eq_sum_inner]
theorem trace_eq_sum_inner {ι : Type*} [Fintype ι] [DecidableEq ι] (T : E →ₗ[𝕜] E)
    (e : OrthonormalBasis ι 𝕜 E) :
    LinearMap.trace 𝕜 E T = ∑ i, ⟪e i, T (e i)⟫_𝕜 := by
  rw [LinearMap.trace_eq_matrix_trace 𝕜 e.toBasis T, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

end Inner

/-! # Exercises 8D -/

section Exercises

variable {F : Type*} [Field F]
  {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- 8D.1: the formula for {lit}`tr T` to be found. -/
noncomputable def trace_8D_1 {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (v w : E) : 𝕜 := sorry

/-- 8D.1 For {lit}`Tu = ⟨u, v⟩w` (mathlib: {lit}`⟪v, u⟫ • w`),
{lit}`tr T = trace_8D_1 v w`. -/
theorem exercise_8D_1 {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (v w : E) (T : E →ₗ[𝕜] E)
    (hT : ∀ u, T u = ⟪v, u⟫_𝕜 • w) :
    LinearMap.trace 𝕜 E T = trace_8D_1 v w := by
  sorry

/-- 8D.2 If {lit}`P² = P` then {lit}`tr P = dim range P`. -/
theorem exercise_8D_2 (P : V →ₗ[F] V) (hP : P ∘ₗ P = P) :
    LinearMap.trace F V P = (finrank F (LinearMap.range P) : F) := by
  sorry

/-- 8D.3 If {lit}`T⁵ = T` over {lit}`ℂ`, then the real and imaginary parts of
{lit}`tr T` are both integers. -/
theorem exercise_8D_3 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) (h : T ^ 5 = T) :
    (∃ a : ℤ, (LinearMap.trace ℂ V T).re = a) ∧
      (∃ b : ℤ, (LinearMap.trace ℂ V T).im = b) := by
  sorry

/-- 8D.4 {lit}`tr T∗` is the complex conjugate of {lit}`tr T`. -/
theorem exercise_8D_4 {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (T : E →ₗ[𝕜] E) :
    LinearMap.trace 𝕜 E T∗ = (starRingEnd 𝕜) (LinearMap.trace 𝕜 E T) := by
  sorry

/-- 8D.5 A positive operator with trace {lit}`0` is {lit}`0`. -/
theorem exercise_8D_5 {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (T : E →ₗ[𝕜] E) (hT : T.IsPositive)
    (h : LinearMap.trace 𝕜 E T = 0) : T = 0 := by
  sorry

open scoped ComplexOrder in
/-- 8D.6 For orthogonal projections {lit}`P = P_U`, {lit}`Q = P_W`,
{lit}`tr(PQ) ≥ 0`. -/
theorem exercise_8D_6 {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (U W : Submodule 𝕜 E) :
    0 ≤ LinearMap.trace 𝕜 E (U.starProjection.toLinearMap ∘ₗ W.starProjection.toLinearMap) := by
  sorry

/-- 8D.7 The operator on {lit}`ℂ³` with the given matrix. -/
noncomputable def T_8D_7 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  Matrix.toLin' !![51, -12, -21; 60, -40, -28; 57, -68, 1]

/-- 8D.7: the third eigenvalue to be found. -/
noncomputable def eigenvalue_8D_7 : ℂ := sorry

/-- 8D.7 Given that {lit}`−48` and {lit}`24` are eigenvalues of {lit}`T`,
{lit}`eigenvalue_8D_7` is the third. -/
theorem exercise_8D_7 (h1 : Module.End.HasEigenvalue T_8D_7 (-48))
    (h2 : Module.End.HasEigenvalue T_8D_7 24) :
    Module.End.HasEigenvalue T_8D_7 eigenvalue_8D_7 ∧ eigenvalue_8D_7 ≠ -48 ∧
      eigenvalue_8D_7 ≠ 24 := by
  sorry

/-- 8D.8 Prove or give a counterexample: if {lit}`S, T ∈ ℒ(V)`, then
{lit}`tr(ST) = (tr S)(tr T)`. -/
def exercise_8D_8 {K : Type u} [Field K] :
    Decidable (∀ (E : Type u) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      (S T : E →ₗ[K] E),
      LinearMap.trace K E (S ∘ₗ T) =
        LinearMap.trace K E S * LinearMap.trace K E T) := by
  -- first line should be `apply isTrue` or `apply isFalse`
  sorry

/-- 8D.9 If {lit}`tr(ST) = 0` for all {lit}`S ∈ ℒ(V)`, then {lit}`T = 0`. -/
theorem exercise_8D_9 (T : V →ₗ[F] V)
    (h : ∀ S : V →ₗ[F] V, LinearMap.trace F V (S ∘ₗ T) = 0) : T = 0 := by
  sorry

/-- 8D.10 The trace is the only linear functional {lit}`τ` on {lit}`ℒ(V)` with
{lit}`τ(ST) = τ(TS)` and {lit}`τ(I) = dim V`. -/
theorem exercise_8D_10 (τ : (V →ₗ[F] V) →ₗ[F] F)
    (hcomm : ∀ S T : V →ₗ[F] V, τ (S ∘ₗ T) = τ (T ∘ₗ S))
    (hid : τ LinearMap.id = (finrank F V : F)) :
    ∀ T : V →ₗ[F] V, τ T = LinearMap.trace F V T := by
  sorry

/-- 8D.11 {lit}`tr(T∗T) = ∑ₖ ∑ⱼ |⟨Teₖ, fⱼ⟩|²` for orthonormal bases {lit}`e`,
{lit}`f`. -/
theorem exercise_8D_11 {𝕜 : Type*} [RCLike 𝕜] {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
    {n m : ℕ} (T : E →ₗ[𝕜] G) (e : OrthonormalBasis (Fin n) 𝕜 E)
    (f : OrthonormalBasis (Fin m) 𝕜 G) :
    LinearMap.trace 𝕜 E (T∗ ∘ₗ T) = ((∑ k, ∑ j, ‖⟪f j, T (e k)⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  sorry

/-- 8D.12 (a) {lit}`⟨S, T⟩ = tr(T∗S)` defines an inner product on {lit}`ℒ(V, W)`.
In mathlib's slot order (conjugate-linear in the first argument) this is
{lit}`⟪S, T⟫ = tr(S∗T)`. -/
theorem exercise_8D_12a {𝕜 : Type*} [RCLike 𝕜] {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G] :
    ∃ core : InnerProductSpace.Core 𝕜 (E →ₗ[𝕜] G),
      ∀ S T : E →ₗ[𝕜] G, core.inner S T = LinearMap.trace 𝕜 E (S∗ ∘ₗ T) := by
  sorry

/-- 8D.12 (b) With respect to orthonormal bases {lit}`e` of {lit}`V` and
{lit}`f` of {lit}`W`, the inner product of (a) is the standard inner product of
the matrices viewed as elements of {lit}`𝔽^{mn}`. -/
theorem exercise_8D_12b {𝕜 : Type*} [RCLike 𝕜] {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
    {n m : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 E) (f : OrthonormalBasis (Fin m) 𝕜 G)
    (S T : E →ₗ[𝕜] G) :
    LinearMap.trace 𝕜 E (S∗ ∘ₗ T) =
      ∑ j, ∑ k, (starRingEnd 𝕜) (LinearMap.toMatrix e.toBasis f.toBasis S j k) *
        LinearMap.toMatrix e.toBasis f.toBasis T j k := by
  sorry

/-- 8D.13: the operators to be found. -/
noncomputable def S_8D_13 (F : Type*) [Field F] : Polynomial F →ₗ[F] Polynomial F := sorry

/-- 8D.13: the operators to be found. -/
noncomputable def T_8D_13 (F : Type*) [Field F] : Polynomial F →ₗ[F] Polynomial F := sorry

/-- 8D.13 {lit}`ST − TS = I` on {lit}`𝒫(𝔽)` (impossible in finite dimensions,
8.57). -/
theorem exercise_8D_13 : S_8D_13 F ∘ₗ T_8D_13 F - T_8D_13 F ∘ₗ S_8D_13 F = LinearMap.id := by
  sorry

end Exercises

end LADR.Section_8D
