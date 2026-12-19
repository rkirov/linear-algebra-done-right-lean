module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import LinearAlgebraDoneRightLean.Section_7C
public import LinearAlgebraDoneRightLean.Section_7D
public import LinearAlgebraDoneRightLean.Section_7E
public import Mathlib.Tactic.Linter.Style
public import CompanionHelper

/-!
# Axler, *Linear Algebra Done Right* (4e) — Section 7F: Consequences of Singular Value Decomposition

Norms of linear maps (7.82–7.91), best approximation by maps of lower rank (7.92), the
polar decomposition (7.93), and ellipsoids, parallelepipeds and boxes (7.95–7.107) are
formalized. Of the volume subsection, Axler's informal definitions 7.108–7.110 stay in
prose; 7.111 is proved measure-theoretically in 9C.
-/

@[expose] public section

namespace LADR.Section_7F

open scoped InnerProductSpace RealInnerProductSpace ComplexConjugate Matrix
open Module (finrank)
open Module.End (HasEigenvalue HasEigenvector)
open LADR.Section_7C LADR.Section_7D LADR.Section_7E

variable {𝕜 : Type*} [RCLike 𝕜]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]

/-! # Norms of Linear Maps -/

omit [FiniteDimensional 𝕜 V] in
/-- Pythagoras for an orthonormal family: {lit}`‖∑ aᵢ gᵢ‖² = ∑ ‖aᵢ‖²`. -/
theorem norm_sum_smul_sq {ι : Type*} [Fintype ι] {g : ι → V} (hg : Orthonormal 𝕜 g)
    (a : ι → 𝕜) : ‖∑ i, a i • g i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  rw [← @inner_self_eq_norm_sq 𝕜, hg.inner_sum a a, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

omit [FiniteDimensional 𝕜 V] in
/-- Pythagoras when the family is orthonormal on {lit}`{i // p i}` and the coefficients
vanish off it. -/
theorem norm_sum_smul_sq_subtype {ι : Type*} [Fintype ι] {g : ι → V} {p : ι → Prop}
    [DecidablePred p] (hg : Orthonormal 𝕜 (fun i : {i // p i} => g i.1)) {a : ι → 𝕜}
    (ha : ∀ i, ¬ p i → a i = 0) : ‖∑ i, a i • g i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  have e1 : (∑ i, a i • g i) = ∑ i : {i // p i}, a i.1 • g i.1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) (fun i => a i • g i)]
    exact (Finset.sum_filter_of_ne fun i _ h => by
      by_contra hp; exact h (by rw [ha i hp, zero_smul])).symm
  have e2 : (∑ i, ‖a i‖ ^ 2) = ∑ i : {i // p i}, ‖a i.1‖ ^ 2 := by
    rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) (fun i => ‖a i‖ ^ 2)]
    exact (Finset.sum_filter_of_ne fun i _ h => by
      by_contra hp; exact h (by simp [ha i hp])).symm
  rw [e1, e2]; exact norm_sum_smul_sq hg _

/-! 7.82 Upper bound for {lit}`‖T v‖`

For {lit}`T ∈ ℒ(V, W)` with largest singular value {lit}`s₁`, {lit}`‖T v‖ ≤ s₁ ‖v‖`.
Axler's proof: by the singular value decomposition (7.83)
{lit}`T v = s₁⟨v, e₁⟩f₁ + ⋯ + sₘ⟨v, eₘ⟩fₘ`, so
{lit}`‖T v‖² = s₁²|⟨v, e₁⟩|² + ⋯ + sₘ²|⟨v, eₘ⟩|² ≤ s₁²(|⟨v, e₁⟩|² + ⋯) ≤ s₁²‖v‖²`. We write
{lit}`s₁` as {lit}`⨆ᵢ sᵢ`, which also covers {lit}`V = 0`. -/

/-- 7.83 and Pythagoras: {lit}`‖T v‖² = ∑ sᵢ² |⟨v, eᵢ⟩|²`. -/
theorem norm_apply_sq_eq_sum (T : V →ₗ[𝕜] W) (v : V) :
    ‖T v‖ ^ 2 = ∑ i, (singularValues T i) ^ 2 * ‖⟪svdBasis T i, v⟫_𝕜‖ ^ 2 := by
  have hTv : T v = ∑ i, ((singularValues T i : 𝕜) * ⟪svdBasis T i, v⟫_𝕜) • svdImage T i := by
    rw [svd_apply T v]
    exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _)
  rw [hTv, norm_sum_smul_sq_subtype (svdImage_orthonormal T)
    (fun i hi => by simp only [ne_eq, not_not] at hi; simp [hi])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]

@[avoiding ContinuousLinearMap.le_opNorm]
theorem norm_apply_le_iSup_singularValues (T : V →ₗ[𝕜] W) (v : V) :
    ‖T v‖ ≤ (⨆ i, singularValues T i) * ‖v‖ := by
  set e := svdBasis T
  set M := ⨆ i, singularValues T i with hM
  have hbdd : BddAbove (Set.range (singularValues T)) := (Set.finite_range _).bddAbove
  have hM0 : 0 ≤ M := Real.iSup_nonneg (singularValues_nonneg T)
  -- ‖T v‖² = ∑ sᵢ² |⟨v, eᵢ⟩|² ≤ s₁² ∑ |⟨v, eᵢ⟩|² = s₁² ‖v‖²
  have hbound : ‖T v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [norm_apply_sq_eq_sum, mul_pow, LADR.Section_6B.parseval e v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (singularValues_nonneg T i) (le_ciSup hbdd i) 2) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))
    two_ne_zero).mp hbound

/-! 7.85 The maximum of {lit}`‖T v‖` over {lit}`‖v‖ ≤ 1` exists and is the largest singular
value: 7.82 bounds every such {lit}`‖T v‖` by {lit}`s₁`, and {lit}`‖T e₁‖ = s₁`. -/

theorem isGreatest_norm_image_closedBall (T : V →ₗ[𝕜] W) :
    IsGreatest ((fun v => ‖T v‖) '' Metric.closedBall (0 : V) 1) (⨆ i, singularValues T i) := by
  have hbdd : BddAbove (Set.range (singularValues T)) := (Set.finite_range _).bddAbove
  have hM0 : 0 ≤ ⨆ i, singularValues T i := Real.iSup_nonneg (singularValues_nonneg T)
  refine ⟨?_, ?_⟩
  · by_cases hV : finrank 𝕜 V = 0
    · -- `V = 0`: no singular values, and the maximum is `‖T 0‖ = 0`
      have hE : IsEmpty (Fin (finrank 𝕜 V)) := by rw [hV]; infer_instance
      refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
      simp
    · -- the largest singular value is `s₁ = ‖T e₁‖`
      set i0 : Fin (finrank 𝕜 V) := ⟨0, Nat.pos_of_ne_zero hV⟩
      have : Nonempty (Fin (finrank 𝕜 V)) := ⟨i0⟩
      have hmax : (⨆ i, singularValues T i) = singularValues T i0 :=
        le_antisymm (ciSup_le fun i => singularValues_antitone T (Fin.le_def.mpr (Nat.zero_le _)))
          (le_ciSup hbdd i0)
      refine ⟨svdBasis T i0, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, (svdBasis T).orthonormal.1 i0]
      · rw [hmax]; exact norm_image_svdBasis T i0
  · rintro _ ⟨v, hv, rfl⟩
    calc ‖T v‖ ≤ (⨆ i, singularValues T i) * ‖v‖ := norm_apply_le_iSup_singularValues T v
      _ ≤ (⨆ i, singularValues T i) * 1 :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv) hM0
      _ = _ := mul_one _

/-! 7.86 Definition: norm of a linear map, ‖·‖

Axler defines {lit}`‖T‖ = max{‖T v‖ : v ∈ V and ‖v‖ ≤ 1}`; by 7.85 the maximum exists, so we
define {lit}`opNorm T` as the supremum and record that it is attained
({lit}`opNorm_isGreatest`). (mathlib's operator norm of {lit}`T.toContinuousLinearMap` is
the same number, but we work from Axler's definition.) -/
noncomputable def opNorm (T : V →ₗ[𝕜] W) : ℝ :=
  sSup ((fun v => ‖T v‖) '' Metric.closedBall (0 : V) 1)

/-- The maximum in 7.86 is attained (7.85). -/
theorem opNorm_isGreatest (T : V →ₗ[𝕜] W) :
    IsGreatest ((fun v => ‖T v‖) '' Metric.closedBall (0 : V) 1) (opNorm T) := by
  rw [opNorm, (isGreatest_norm_image_closedBall T).csSup_eq]
  exact isGreatest_norm_image_closedBall T

theorem norm_apply_le_opNorm (T : V →ₗ[𝕜] W) {v : V} (hv : ‖v‖ ≤ 1) : ‖T v‖ ≤ opNorm T :=
  (opNorm_isGreatest T).2 ⟨v, mem_closedBall_zero_iff.mpr hv, rfl⟩

theorem exists_norm_apply_eq_opNorm (T : V →ₗ[𝕜] W) :
    ∃ v : V, ‖v‖ ≤ 1 ∧ ‖T v‖ = opNorm T := by
  obtain ⟨v, hv, h⟩ := (opNorm_isGreatest T).1
  exact ⟨v, mem_closedBall_zero_iff.mp hv, h⟩

/-- 7.88(a) / 7.85: {lit}`‖T‖` is the largest singular value of {lit}`T`. -/
theorem opNorm_eq_iSup_singularValues (T : V →ₗ[𝕜] W) :
    opNorm T = ⨆ i, singularValues T i :=
  (isGreatest_norm_image_closedBall T).csSup_eq

/-- Each singular value is at most the norm ({lit}`‖T eₖ‖ = sₖ` and {lit}`‖eₖ‖ = 1`). -/
theorem singularValues_le_opNorm (T : V →ₗ[𝕜] W) (i : Fin (finrank 𝕜 V)) :
    singularValues T i ≤ opNorm T := by
  rw [← norm_image_svdBasis]
  exact norm_apply_le_opNorm T ((svdBasis T).orthonormal.1 i).le

/-- 7.87(a) {lit}`‖T‖ ≥ 0`: every {lit}`‖T v‖ ≥ 0`. -/
@[avoiding norm_nonneg']
theorem opNorm_nonneg (T : V →ₗ[𝕜] W) : 0 ≤ opNorm T :=
  (norm_nonneg _).trans (norm_apply_le_opNorm T (v := 0) (by simp))

/-- 7.87(b) {lit}`‖T‖ = 0 ⟺ T = 0`. Axler's proof: if {lit}`‖T‖ = 0` and {lit}`u ≠ 0`, then
{lit}`T u = ‖u‖ T(u/‖u‖) = 0` because {lit}`u/‖u‖` has norm 1. -/
theorem opNorm_eq_zero {T : V →ₗ[𝕜] W} : opNorm T = 0 ↔ T = 0 := by
  constructor
  · intro h
    ext u
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have hn : (‖u‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
    have h1 : ‖T ((‖u‖ : 𝕜)⁻¹ • u)‖ ≤ 0 := by
      rw [← h]
      refine norm_apply_le_opNorm T (le_of_eq ?_)
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    have h2 : T ((‖u‖ : 𝕜)⁻¹ • u) = 0 := norm_le_zero_iff.mp h1
    rw [map_smul, smul_eq_zero, inv_eq_zero] at h2
    rw [LinearMap.zero_apply]
    exact h2.resolve_left hn
  · rintro rfl
    obtain ⟨v, -, hv⟩ := exists_norm_apply_eq_opNorm (0 : V →ₗ[𝕜] W)
    rw [← hv, LinearMap.zero_apply, norm_zero]

/-- 7.87(c) {lit}`‖λ T‖ = |λ| ‖T‖` (Axler's {lit}`|λ|` is {lit}`‖λ‖` for the scalar field):
{lit}`max{‖λ T v‖} = |λ| max{‖T v‖}`. -/
theorem opNorm_smul (c : 𝕜) (T : V →ₗ[𝕜] W) : opNorm (c • T) = ‖c‖ * opNorm T := by
  apply le_antisymm
  · obtain ⟨v, hv, h⟩ := exists_norm_apply_eq_opNorm (c • T)
    rw [← h, LinearMap.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_apply_le_opNorm T hv) (norm_nonneg c)
  · obtain ⟨v, hv, h⟩ := exists_norm_apply_eq_opNorm T
    rw [← h, ← norm_smul, ← LinearMap.smul_apply]
    exact norm_apply_le_opNorm (c • T) hv

/-- 7.87(d) Triangle inequality {lit}`‖S + T‖ ≤ ‖S‖ + ‖T‖`. Axler's proof: take {lit}`v`
with {lit}`‖v‖ ≤ 1` and {lit}`‖S + T‖ = ‖(S + T) v‖ ≤ ‖S v‖ + ‖T v‖`. -/
theorem opNorm_add_le (S T : V →ₗ[𝕜] W) : opNorm (S + T) ≤ opNorm S + opNorm T := by
  obtain ⟨v, hv, h⟩ := exists_norm_apply_eq_opNorm (S + T)
  rw [← h, LinearMap.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (norm_apply_le_opNorm S hv) (norm_apply_le_opNorm T hv))

/-- 7.89 The fundamental inequality {lit}`‖T v‖ ≤ ‖T‖ ‖v‖`: for {lit}`v ≠ 0`,
{lit}`‖T(v/‖v‖)‖ ≤ ‖T‖`. -/
theorem opNorm_apply_le (T : V →ₗ[𝕜] W) (v : V) : ‖T v‖ ≤ opNorm T * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h := norm_apply_le_opNorm T (v := (‖v‖ : 𝕜)⁻¹ • v) (le_of_eq (by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hpos.ne']))
  rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_le_iff₀ hpos] at h
  linarith

/-- 7.88(c) {lit}`‖T‖` is the smallest {lit}`c ≥ 0` with {lit}`‖T v‖ ≤ c ‖v‖` for all
{lit}`v`: for {lit}`0 ≤ c`, {lit}`‖T‖ ≤ c ⟺ ∀ v, ‖T v‖ ≤ c ‖v‖`. -/
@[avoiding ContinuousLinearMap.opNorm_le_iff]
theorem opNorm_le_iff {T : V →ₗ[𝕜] W} {c : ℝ} (hc : 0 ≤ c) :
    opNorm T ≤ c ↔ ∀ v, ‖T v‖ ≤ c * ‖v‖ := by
  constructor
  · intro h v
    exact (opNorm_apply_le T v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  · intro h
    obtain ⟨v, hv, hTv⟩ := exists_norm_apply_eq_opNorm T
    rw [← hTv]
    exact (h v).trans (by simpa using mul_le_mul_of_nonneg_left hv hc)

/-- A nonzero space has a unit vector: normalize any nonzero vector. -/
theorem exists_norm_eq_one (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [Nontrivial V] : ∃ u : V, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨(‖v‖ : 𝕜)⁻¹ • v, ?_⟩
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- 7.88(b) {lit}`‖T‖ = max{‖T v‖ : ‖v‖ = 1}`. Axler's proof: for {lit}`0 < ‖v‖ ≤ 1`, the unit
vector {lit}`u = v/‖v‖` has {lit}`‖T u‖ = ‖T v‖/‖v‖ ≥ ‖T v‖`, so the maximum over the ball is
attained on the sphere. ({lit}`V ≠ 0`, so that the sphere is nonempty.) -/
@[avoiding ContinuousLinearMap.sSup_sphere_eq_norm]
theorem opNorm_isGreatest_sphere [Nontrivial V] (T : V →ₗ[𝕜] W) :
    IsGreatest ((fun v => ‖T v‖) '' Metric.sphere (0 : V) 1) (opNorm T) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv, hTv⟩ := exists_norm_apply_eq_opNorm T
    rcases eq_or_ne v 0 with rfl | hv0
    · -- the maximum is 0; any unit vector attains it
      obtain ⟨u, hu⟩ := exists_norm_eq_one 𝕜 (V := V)
      refine ⟨u, mem_sphere_zero_iff_norm.mpr hu, le_antisymm ?_ ?_⟩
      · exact norm_apply_le_opNorm T hu.le
      · rw [← hTv, map_zero, norm_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      refine ⟨(‖v‖ : 𝕜)⁻¹ • v, mem_sphere_zero_iff_norm.mpr ?_, le_antisymm ?_ ?_⟩
      · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hpos.ne']
      · exact norm_apply_le_opNorm T (le_of_eq (by
          rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hpos.ne']))
      · -- ‖T u‖ = ‖T v‖ / ‖v‖ ≥ ‖T v‖ = ‖T‖
        show opNorm T ≤ ‖T ((‖v‖ : 𝕜)⁻¹ • v)‖
        rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, ← hTv,
          le_inv_mul_iff₀ hpos]
        exact mul_le_of_le_one_left (norm_nonneg _) hv
  · rintro _ ⟨v, hv, rfl⟩
    exact norm_apply_le_opNorm T (mem_sphere_zero_iff_norm.mp hv).le

/-! 7.90 Example: norms

The fourth bullet (a {lit}`5×5` matrix whose norms are only known numerically) is
not formalized. -/

/-- 7.90 (first bullet) The identity operator has norm {lit}`1` (when {lit}`V ≠ 0`). -/
@[avoiding ContinuousLinearMap.norm_id]
theorem opNorm_id [Nontrivial V] : opNorm (LinearMap.id : V →ₗ[𝕜] V) = 1 := by
  apply le_antisymm
  · exact (opNorm_le_iff zero_le_one).mpr fun v => by simp
  · obtain ⟨u, hu⟩ := exists_norm_eq_one 𝕜 (V := V)
    have := norm_apply_le_opNorm (LinearMap.id : V →ₗ[𝕜] V) hu.le
    rwa [LinearMap.id_apply, hu] at this

/-- 7.90 (second bullet) The operator on {lit}`𝔽ⁿ` whose matrix is all {lit}`1`'s has
norm {lit}`n`. -/
theorem opNorm_toEuclideanLin_ones (n : ℕ) :
    opNorm (Matrix.toEuclideanLin (Matrix.of fun _ _ : Fin n => (1 : 𝕜))) = n := by
  set T := Matrix.toEuclideanLin (Matrix.of fun _ _ : Fin n => (1 : 𝕜))
  set one : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 fun _ => 1
  -- `T v = ⟨v, 1⟩ 1`, and `‖1‖² = n`
  have hT : ∀ v, T v = ⟪one, v⟫_𝕜 • one := by
    intro v; ext i; simp [T, one, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, PiLp.inner_apply]
  have hone : ‖one‖ ^ 2 = n := by simp [one, EuclideanSpace.norm_sq_eq]
  apply le_antisymm
  · -- Cauchy–Schwarz: `‖T v‖ = |⟨v, 1⟩| ‖1‖ ≤ ‖1‖² ‖v‖`
    refine (opNorm_le_iff (Nat.cast_nonneg n)).mpr fun v => ?_
    rw [hT, norm_smul, ← hone]
    nlinarith [norm_inner_le_norm (𝕜 := 𝕜) one v, norm_nonneg one]
  · -- `T 1 = n • 1`
    rcases (norm_nonneg one).eq_or_lt with h0 | hpos
    · rw [← hone, ← h0]; simpa using opNorm_nonneg T
    have h := opNorm_apply_le T one
    rw [hT, norm_smul, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
      abs_of_nonneg (sq_nonneg _), hone] at h
    exact le_of_mul_le_mul_right h hpos

/-- 7.90 (third bullet) If {lit}`V` has an orthonormal basis of eigenvectors of
{lit}`T` with eigenvalues {lit}`λᵢ`, then {lit}`‖T‖ = maxᵢ |λᵢ|`. -/
theorem opNorm_eq_iSup_norm_eigenvalues {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 V)
    (T : V →ₗ[𝕜] V) (μ : ι → 𝕜) (hb : ∀ i, T (b i) = μ i • b i) :
    opNorm T = ⨆ i, ‖μ i‖ := by
  have hM : ∀ i, ‖μ i‖ ≤ ⨆ i, ‖μ i‖ := fun i =>
    le_ciSup (f := fun i => ‖μ i‖) (Set.finite_range _).bddAbove i
  have hM0 : 0 ≤ ⨆ i, ‖μ i‖ := Real.iSup_nonneg fun i => norm_nonneg _
  apply le_antisymm
  · -- `‖T v‖² = ∑ |λᵢ|²|⟨v, eᵢ⟩|² ≤ M² ∑ |⟨v, eᵢ⟩|² = M²‖v‖²`
    refine (opNorm_le_iff hM0).mpr fun v => ?_
    have hTv : T v = ∑ i, (μ i * ⟪b i, v⟫_𝕜) • b i := by
      conv_lhs => rw [← b.sum_repr' v]
      simp only [map_sum, map_smul, hb, smul_smul, mul_comm]
    have key : ‖T v‖ ^ 2 ≤ ((⨆ i, ‖μ i‖) * ‖v‖) ^ 2 := by
      rw [hTv, norm_sum_smul_sq b.orthonormal, mul_pow, ← b.sum_sq_norm_inner_right v,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM i) 2) (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))
      two_ne_zero).mp key
  · -- `‖T eᵢ‖ = |λᵢ|`
    refine Real.iSup_le (fun i => ?_) (opNorm_nonneg T)
    have := opNorm_apply_le T (b i)
    rwa [hb, norm_smul, b.orthonormal.1 i, mul_one, mul_one] at this

/-- 7.91 half: {lit}`‖T*‖ ≤ ‖T‖`, from
{lit}`‖T* w‖² = ⟨T T* w, w⟩ ≤ ‖T T* w‖ ‖w‖ ≤ ‖T‖ ‖T* w‖ ‖w‖` and 7.88(c). -/
theorem opNorm_adjoint_le (T : V →ₗ[𝕜] W) : opNorm T∗ ≤ opNorm T := by
  refine (opNorm_le_iff (opNorm_nonneg T)).mpr fun w => ?_
  have h : ‖T∗ w‖ * ‖T∗ w‖ ≤ ‖T∗ w‖ * (opNorm T * ‖w‖) := by
    calc ‖T∗ w‖ * ‖T∗ w‖ = RCLike.re ⟪T (T∗ w), w⟫_𝕜 := by
          rw [← LinearMap.adjoint_inner_right T (T∗ w) w, ← sq, ← @inner_self_eq_norm_sq 𝕜]
      _ ≤ ‖⟪T (T∗ w), w⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖T (T∗ w)‖ * ‖w‖ := norm_inner_le_norm _ _
      _ ≤ (opNorm T * ‖T∗ w‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (opNorm_apply_le T _) (norm_nonneg w)
      _ = ‖T∗ w‖ * (opNorm T * ‖w‖) := by ring
  rcases (norm_nonneg (T∗ w)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (opNorm_nonneg T) (norm_nonneg w)
  · exact le_of_mul_le_mul_left h hpos

/-- 7.91 A linear map and its adjoint have the same norm: {lit}`‖T*‖ = ‖T‖`. Apply
{name}`opNorm_adjoint_le` to {lit}`T` and to {lit}`T*`, using {lit}`(T*)* = T`. -/
@[avoiding ContinuousLinearMap.adjoint.norm_map]
theorem opNorm_adjoint (T : V →ₗ[𝕜] W) : opNorm T∗ = opNorm T :=
  le_antisymm (opNorm_adjoint_le T) (by simpa using opNorm_adjoint_le T∗)

/-! # 7.92 Best approximation by a linear map whose range has dimension {lit}`≤ k`

Lists are 0-indexed, so Axler's {lit}`s_{k+1}` is {lit}`s k`; we also allow {lit}`k = 0`. -/

/-- 7.92 {lit}`Tₖ v = s₁⟨v, e₁⟩f₁ + ⋯ + sₖ⟨v, eₖ⟩fₖ`. -/
noncomputable def truncSVD {m : ℕ} (s : Fin m → ℝ) (e : Fin m → V) (f : Fin m → W) (k : ℕ) :
    V →ₗ[𝕜] W :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < k),
    (s j : 𝕜) • LinearMap.smulRight (innerₛₗ 𝕜 (e j)) (f j)

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
theorem truncSVD_apply {m : ℕ} (s : Fin m → ℝ) (e : Fin m → V) (f : Fin m → W) (k : ℕ)
    (v : V) : truncSVD (𝕜 := 𝕜) s e f k v =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < k), ((s j : 𝕜) * ⟪e j, v⟫_𝕜) • f j := by
  rw [truncSVD, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply, smul_smul]

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
theorem finrank_range_truncSVD_le {m : ℕ} (s : Fin m → ℝ) (e : Fin m → V) (f : Fin m → W)
    (k : ℕ) : finrank 𝕜 (LinearMap.range (truncSVD (𝕜 := 𝕜) s e f k)) ≤ k := by
  classical
  have hsub : LinearMap.range (truncSVD (𝕜 := 𝕜) s e f k) ≤
      Submodule.span 𝕜 ↑((Finset.univ.filter (fun j : Fin m => (j : ℕ) < k)).image f) := by
    rintro _ ⟨v, rfl⟩
    rw [truncSVD_apply]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hj)))
  refine le_trans (le_trans (Submodule.finrank_mono hsub) (finrank_span_finset_le_card _))
    (le_trans Finset.card_image_le ?_)
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter (fun j : Fin m => (j : ℕ) < k))
    (t := Finset.range k) Fin.val
    (fun j hj => by
      simp only [Finset.mem_coe, Finset.mem_filter] at hj
      exact Finset.mem_range.mpr hj.2)
    Fin.val_injective.injOn
  rwa [Finset.card_range] at h

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
/-- {lit}`(T − Tₖ) v = s_{k+1}⟨v, e_{k+1}⟩f_{k+1} + ⋯ + sₘ⟨v, eₘ⟩fₘ`. -/
theorem sub_truncSVD_apply {m : ℕ} {T : V →ₗ[𝕜] W} {s : Fin m → ℝ} {e : Fin m → V}
    {f : Fin m → W} (h : IsSVD T s e f) (k : ℕ) (v : V) :
    (T - truncSVD s e f k : V →ₗ[𝕜] W) v =
      ∑ j : Fin m, (if k ≤ (j : ℕ) then (s j : 𝕜) * ⟪e j, v⟫_𝕜 else 0) • f j := by
  rw [LinearMap.sub_apply, h.apply_eq, truncSVD_apply, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  split_ifs with h1 h2 <;> first | omega | simp

/-- 7.92, first half of the proof: {lit}`‖T − Tₖ‖ ≤ s_{k+1}`. -/
theorem opNorm_sub_truncSVD_le {m : ℕ} {T : V →ₗ[𝕜] W} {s : Fin m → ℝ} {e : Fin m → V}
    {f : Fin m → W} (hs : Antitone s) (h : IsSVD T s e f) {k : ℕ} (hk : k < m) :
    opNorm (T - truncSVD s e f k) ≤ s ⟨k, hk⟩ := by
  refine (opNorm_le_iff (h.pos _).le).mpr fun v => ?_
  -- `‖(T − Tₖ)v‖² = s_{k+1}²|⟨v, e_{k+1}⟩|² + ⋯ ≤ s_{k+1}²(|⟨v, e_{k+1}⟩|² + ⋯) ≤ s_{k+1}²‖v‖²`
  have key : ‖(T - truncSVD s e f k : V →ₗ[𝕜] W) v‖ ^ 2 ≤ (s ⟨k, hk⟩ * ‖v‖) ^ 2 := by
    rw [sub_truncSVD_apply h, norm_sum_smul_sq h.orthonormal_right, mul_pow]
    calc ∑ j : Fin m, ‖if k ≤ (j : ℕ) then (s j : 𝕜) * ⟪e j, v⟫_𝕜 else 0‖ ^ 2
        ≤ ∑ j : Fin m, s ⟨k, hk⟩ ^ 2 * ‖⟪e j, v⟫_𝕜‖ ^ 2 := Finset.sum_le_sum fun j _ => by
          split_ifs with hj
          · rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.pos _).le
              (hs (show (⟨k, hk⟩ : Fin m) ≤ j from hj)) 2) (sq_nonneg _)
          · rw [norm_zero, zero_pow two_ne_zero]; positivity
      _ = s ⟨k, hk⟩ ^ 2 * ∑ j, ‖⟪e j, v⟫_𝕜‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ s ⟨k, hk⟩ ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left
          (LADR.Section_6B.bessel h.orthonormal_left v _) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (h.pos _).le (norm_nonneg _))
    two_ne_zero).mp key

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
/-- {lit}`(T − Tₖ) e_{k+1} = s_{k+1} f_{k+1}`. -/
theorem sub_truncSVD_apply_left {m : ℕ} {T : V →ₗ[𝕜] W} {s : Fin m → ℝ} {e : Fin m → V}
    {f : Fin m → W} (h : IsSVD T s e f) {k : ℕ} (hk : k < m) :
    (T - truncSVD s e f k : V →ₗ[𝕜] W) (e ⟨k, hk⟩) = (s ⟨k, hk⟩ : 𝕜) • f ⟨k, hk⟩ := by
  rw [LinearMap.sub_apply, h.apply_left, truncSVD_apply, Finset.sum_eq_zero, sub_zero]
  intro j hj
  have hne : j ≠ ⟨k, hk⟩ := fun hjk => by
    subst hjk; simp at hj
  rw [orthonormal_iff_ite.mp h.orthonormal_left, ite_eq_right hne, mul_zero, zero_smul]

/-- 7.92, the equality {lit}`‖T − Tₖ‖ = s_{k+1}` is attained at {lit}`e_{k+1}`. -/
theorem le_opNorm_sub_truncSVD {m : ℕ} {T : V →ₗ[𝕜] W} {s : Fin m → ℝ} {e : Fin m → V}
    {f : Fin m → W} (h : IsSVD T s e f) {k : ℕ} (hk : k < m) :
    s ⟨k, hk⟩ ≤ opNorm (T - truncSVD s e f k) := by
  have happ := opNorm_apply_le (T - truncSVD s e f k) (e ⟨k, hk⟩)
  rwa [sub_truncSVD_apply_left h hk, norm_smul, RCLike.norm_ofReal, abs_of_pos (h.pos _),
    h.orthonormal_right.1, h.orthonormal_left.1, mul_one, mul_one] at happ

/-- 7.92, second half of the proof: if {lit}`dim range S ≤ k` then
{lit}`‖T − S‖ ≥ s_{k+1}`. Axler: {lit}`S e₁, …, S e_{k+1}` is linearly dependent, giving a
nonzero {lit}`v = a₁e₁ + ⋯ + a_{k+1}e_{k+1}` with {lit}`S v = 0`, and
{lit}`‖(T − S) v‖² = ‖T v‖² = s₁²|a₁|² + ⋯ + s_{k+1}²|a_{k+1}|² ≥ s_{k+1}²‖v‖²`. -/
theorem le_opNorm_sub_of_rank_le {m : ℕ} {T : V →ₗ[𝕜] W} {s : Fin m → ℝ} {e : Fin m → V}
    {f : Fin m → W} (hs : Antitone s) (h : IsSVD T s e f) {k : ℕ} (hk : k < m)
    (S : V →ₗ[𝕜] W) (hrank : finrank 𝕜 (LinearMap.range S) ≤ k) :
    s ⟨k, hk⟩ ≤ opNorm (T - S) := by
  classical
  have hle : k + 1 ≤ m := hk
  have heo : Orthonormal 𝕜 (fun i : Fin (k + 1) => e (Fin.castLE hle i)) :=
    h.orthonormal_left.comp _ (Fin.castLE_injective hle)
  have hfo : Orthonormal 𝕜 (fun i : Fin (k + 1) => f (Fin.castLE hle i)) :=
    h.orthonormal_right.comp _ (Fin.castLE_injective hle)
  -- `S e₁, …, S e_{k+1}` is a list of length `k + 1` in `range S`, which has dimension `≤ k`
  have hdep : ¬ LinearIndependent 𝕜 (fun i : Fin (k + 1) =>
      (⟨S (e (Fin.castLE hle i)), LinearMap.mem_range_self S _⟩ : LinearMap.range S)) := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨a, ha, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hdep
  -- `v = a₁ e₁ + ⋯ + a_{k+1} e_{k+1}` is nonzero and `S v = 0`
  set v := ∑ i, a i • e (Fin.castLE hle i) with hv
  have hvne : v ≠ 0 := fun h0 =>
    hi0 (Fintype.linearIndependent_iff.mp heo.linearIndependent a h0 i0)
  have hSv : S v = 0 := by
    have := congrArg Subtype.val ha
    simpa [hv, map_sum, map_smul] using this
  have hTv : T v = ∑ i, (a i * s (Fin.castLE hle i)) • f (Fin.castLE hle i) := by
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, h.apply_left, smul_smul]
  have key : (s ⟨k, hk⟩ * ‖v‖) ^ 2 ≤ ‖T v‖ ^ 2 := by
    rw [hTv, norm_sum_smul_sq hfo, mul_pow, hv, norm_sum_smul_sq heo, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs, mul_comm (‖a i‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.pos _).le
      (hs (show Fin.castLE hle i ≤ ⟨k, hk⟩ from Nat.lt_succ_iff.mp i.2)) 2) (sq_nonneg _)
  have h1 : s ⟨k, hk⟩ * ‖v‖ ≤ ‖(T - S) v‖ := by
    rw [LinearMap.sub_apply, hSv, sub_zero]
    exact (pow_le_pow_iff_left₀ (mul_nonneg (h.pos _).le (norm_nonneg _)) (norm_nonneg _)
      two_ne_zero).mp key
  exact le_of_mul_le_mul_right (h1.trans (opNorm_apply_le _ v)) (norm_pos_iff.mpr hvne)

omit [FiniteDimensional 𝕜 W] in
/-- 7.92 {lit}`dim range Tₖ = k`: {lit}`Tₖ eⱼ = sⱼ fⱼ` for {lit}`j ≤ k`, so the orthonormal
{lit}`f₁, …, fₖ` lie in {lit}`range Tₖ`. -/
theorem finrank_range_truncSVD {m : ℕ} {T : V →ₗ[𝕜] W} {s : Fin m → ℝ} {e : Fin m → V}
    {f : Fin m → W} (h : IsSVD T s e f) {k : ℕ} (hk : k ≤ m) :
    finrank 𝕜 (LinearMap.range (truncSVD (𝕜 := 𝕜) s e f k)) = k := by
  classical
  refine le_antisymm (finrank_range_truncSVD_le s e f k) ?_
  have happ : ∀ j : Fin m, (j : ℕ) < k → truncSVD (𝕜 := 𝕜) s e f k (e j) = (s j : 𝕜) • f j := by
    intro j hj
    rw [truncSVD_apply, Finset.sum_eq_single j]
    · rw [orthonormal_iff_ite.mp h.orthonormal_left, ite_eq_left rfl, mul_one]
    · intro i _ hi
      rw [orthonormal_iff_ite.mp h.orthonormal_left, ite_eq_right hi, mul_zero, zero_smul]
    · intro hj'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hj'
  have hmem : ∀ i : Fin k, f (Fin.castLE hk i) ∈ LinearMap.range (truncSVD (𝕜 := 𝕜) s e f k) :=
    fun i => ⟨(s (Fin.castLE hk i) : 𝕜)⁻¹ • e (Fin.castLE hk i), by
      rw [map_smul, happ _ i.2, smul_smul,
        inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (h.pos _).ne'), one_smul]⟩
  have hli : LinearIndependent 𝕜 (fun i : Fin k =>
      (⟨_, hmem i⟩ : LinearMap.range (truncSVD (𝕜 := 𝕜) s e f k))) := by
    apply LinearIndependent.of_comp (LinearMap.range (truncSVD (𝕜 := 𝕜) s e f k)).subtype
    exact h.orthonormal_right.linearIndependent.comp _ (Fin.castLE_injective hk)
  simpa using hli.fintype_card_le_finrank

/-- 7.92 Best approximation by a linear map whose range has dimension {lit}`≤ k`: if
{lit}`T v = s₁⟨v, e₁⟩f₁ + ⋯ + sₘ⟨v, eₘ⟩fₘ` is an SVD with {lit}`s₁ ≥ ⋯ ≥ sₘ` and
{lit}`k < m`, then {lit}`min{‖T − S‖ : dim range S ≤ k} = s_{k+1}`, {lit}`dim range Tₖ = k`
and {lit}`‖T − Tₖ‖ = s_{k+1}`. -/
theorem isLeast_opNorm_sub_of_isSVD {m : ℕ} {T : V →ₗ[𝕜] W} {s : Fin m → ℝ} {e : Fin m → V}
    {f : Fin m → W} (hs : Antitone s) (h : IsSVD T s e f) {k : ℕ} (hk : k < m) :
    IsLeast {r : ℝ | ∃ S : V →ₗ[𝕜] W, finrank 𝕜 (LinearMap.range S) ≤ k ∧ opNorm (T - S) = r}
        (s ⟨k, hk⟩) ∧
      finrank 𝕜 (LinearMap.range (truncSVD (𝕜 := 𝕜) s e f k)) = k ∧
      opNorm (T - truncSVD s e f k) = s ⟨k, hk⟩ := by
  have hnorm := le_antisymm (opNorm_sub_truncSVD_le hs h hk) (le_opNorm_sub_truncSVD h hk)
  have hrank := finrank_range_truncSVD h hk.le
  refine ⟨⟨⟨truncSVD s e f k, hrank.le, hnorm⟩, ?_⟩, hrank, hnorm⟩
  rintro r ⟨S, hS, rfl⟩
  exact le_opNorm_sub_of_rank_le hs h hk S hS

/-- 7.92 with {lit}`s₁ ≥ ⋯ ≥ sₘ` the positive singular values of {lit}`T`:
{lit}`min{‖T − S‖ : dim range S ≤ k} = s_{k+1}` for {lit}`k < m`. -/
theorem isLeast_opNorm_sub (T : V →ₗ[𝕜] W) {k : ℕ} (hk : k < finrank 𝕜 (LinearMap.range T)) :
    IsLeast {r : ℝ | ∃ S : V →ₗ[𝕜] W, finrank 𝕜 (LinearMap.range S) ≤ k ∧ opNorm (T - S) = r}
      (singularValues T ⟨k, hk.trans_le (LinearMap.finrank_range_le T)⟩) :=
  (isLeast_opNorm_sub_of_isSVD (fun a b hab => singularValues_antitone T
    (show Fin.castLE (LinearMap.finrank_range_le T) a ≤ Fin.castLE _ b from hab))
    (isSVD_svd T) hk).1

/-! # Polar Decomposition -/

/-! 7.93 Polar decomposition

For {lit}`T ∈ ℒ(V)` there is a unitary {lit}`S` with {lit}`T = S √(T* T)`. Axler's proof:
{lit}`R v = s₁⟨v, e₁⟩e₁ + ⋯ + sₙ⟨v, eₙ⟩eₙ` is positive with {lit}`R² = T* T`, so
{lit}`R = √(T* T)` (7.39); extend the {lit}`fₖ` with {lit}`sₖ ≠ 0` to an orthonormal basis
and set {lit}`S eₖ = fₖ`. -/
theorem polarDecomposition (T : V →ₗ[𝕜] V) :
    ∃ S : V →ₗ[𝕜] V, S ∈ unitary (V →ₗ[𝕜] V) ∧ T = S ∘ₗ sqrt (T∗ ∘ₗ T) := by
  -- Axler's `√(T* T)`: the operator `R v = s₁⟨v, e₁⟩e₁ + ⋯`, i.e. `R eₖ = sₖ eₖ`.
  set R := (svdBasis T).toBasis.constr 𝕜
    (fun i => (singularValues T i : 𝕜) • svdBasis T i) with hRdef
  have hRe : ∀ i, R (svdBasis T i) = (singularValues T i : 𝕜) • svdBasis T i := by
    intro i
    have h : R ((svdBasis T).toBasis i) = (singularValues T i : 𝕜) • svdBasis T i := by
      rw [hRdef]; simp
    rwa [OrthonormalBasis.coe_toBasis] at h
  -- `R` is positive (diagonal with nonnegative entries, 7.38) and `R² = T* T`.
  have hRdiag : HasNonnegDiagonalMatrix R := ⟨_, svdBasis T, singularValues T,
    singularValues_nonneg T, toMatrixOrthonormal_eq_diagonal _ hRe⟩
  have hRpos : R.IsPositive := ((tfae_isPositive R).out 3 1).mp hRdiag
  have hRR : R ∘ₗ R = T∗ ∘ₗ T := by
    apply (svdBasis T).toBasis.ext
    intro i
    rw [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, hRe, map_smul, hRe, smul_smul,
      adjComp_apply_svdBasis, ← RCLike.ofReal_mul, sq]
  -- Extend the orthonormal image frame to a full orthonormal basis `fFull`.
  have hcard : finrank 𝕜 V = Fintype.card (Fin (finrank 𝕜 V)) := (Fintype.card_fin _).symm
  have horth : Orthonormal 𝕜
      (Set.domRestrict {i | singularValues T i ≠ 0} (svdImage T)) := svdImage_orthonormal T
  obtain ⟨fFull, hfFull⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  -- Define `S eₖ = fFull k`.
  set S := (svdBasis T).toBasis.constr 𝕜 (fun i => fFull i) with hS
  have hSe : ∀ i, S (svdBasis T i) = fFull i := by
    intro i
    have h : S ((svdBasis T).toBasis i) = fFull i := by rw [hS]; simp
    rwa [OrthonormalBasis.coe_toBasis] at h
  have hSiso : Isometry S := by
    rw [isometry_iff_orthonormal_image (svdBasis T) S]
    simp only [hSe]
    exact fFull.orthonormal
  -- by 7.39, `R` is `√(T* T)`
  rw [← eq_sqrt (adjoint_comp_self_isPositive T) hRpos hRR]
  refine ⟨S, (mem_unitary_iff_isometry S).mpr hSiso, ?_⟩
  apply (svdBasis T).toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply]
  rw [hRe, map_smul, hSe]
  by_cases h : singularValues T i = 0
  · have hz : T (svdBasis T i) = 0 := by
      have hn : ‖T (svdBasis T i)‖ = 0 := by rw [norm_image_svdBasis, h]
      exact norm_eq_zero.mp hn
    rw [hz, h]; simp
  · rw [hfFull i h]
    exact svdBasis_image_eq T i

/-! # Operators Applied to Ellipsoids and Parallelepipeds -/

/-! 7.95 Definition: ball, {lit}`B`

The ball {lit}`B` in {lit}`V` of radius {lit}`1` centered at {lit}`0`. -/
def ball : Set V := {v : V | ‖v‖ < 1}

theorem ball_eq_metric_ball : (ball : Set V) = Metric.ball 0 1 := by
  ext v; simp [ball]

/-! 7.96 Definition: ellipsoid, {lit}`E(s₁ f₁, …, sₙ fₙ)`, principal axes

For an orthonormal basis {lit}`f₁, …, fₙ` of {lit}`V` and positive numbers
{lit}`s₁, …, sₙ`, the ellipsoid with principal axes {lit}`sₖ fₖ`. Recall the slot
convention: Axler's {lit}`⟨v, fₖ⟩` is mathlib's {lit}`⟪fₖ, v⟫`. -/
def ellipsoid {n : ℕ} (f : Fin n → V) (s : Fin n → ℝ) : Set V :=
  {v : V | ∑ i, ‖⟪f i, v⟫_𝕜‖ ^ 2 / (s i) ^ 2 < 1}

variable (𝕜) in
/-- {lit}`E` is an *ellipsoid* in {lit}`V` (7.96): {lit}`E = E(s₁f₁, …, sₙfₙ)` for some
orthonormal basis {lit}`f₁, …, fₙ` of {lit}`V` and positive {lit}`s₁, …, sₙ`. -/
def IsEllipsoid (E : Set V) : Prop :=
  ∃ (f : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V) (s : Fin (finrank 𝕜 V) → ℝ),
    (∀ i, 0 < s i) ∧ E = ellipsoid (𝕜 := 𝕜) (f ·) s

/-! 7.97 Example: ellipsoids, and 7.98 Notation {lit}`T(Ω)`.

The examples 7.97 ({lit}`E(2f₁, f₂)` in {lit}`ℝ²`, {lit}`E(4f₁, 3f₂, 2f₃)` in
{lit}`ℝ³`) are pictures illustrating 7.96. The notation {lit}`T(Ω)` (7.98) for the
image of {lit}`Ω ⊆ V` under {lit}`T` is mathlib's set image {lit}`T '' Ω`; in
particular {lit}`T(V) = range T`. We use {lit}`T '' Ω` directly below. -/

omit [FiniteDimensional 𝕜 V] in
/-- {lit}`E(f₁, …, fₙ) = B` for every orthonormal basis {lit}`f` (Parseval, 6.30(b)). -/
theorem ellipsoid_one {n : ℕ} (f : OrthonormalBasis (Fin n) 𝕜 V) :
    ellipsoid (𝕜 := 𝕜) (f ·) (fun _ => 1) = ball := by
  ext v
  show (∑ i, ‖⟪f i, v⟫_𝕜‖ ^ 2 / 1 ^ 2 < 1) ↔ ‖v‖ < 1
  simp only [one_pow, div_one]
  rw [← LADR.Section_6B.parseval f v]
  exact sq_lt_one_iff₀ (norm_nonneg v)

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
/-- In an SVD, {lit}`⟨T v, fₖ⟩ = sₖ⟨v, eₖ⟩`. -/
theorem inner_apply_of_isSVD {ι : Type*} [Fintype ι] {T : V →ₗ[𝕜] W} {s : ι → ℝ}
    {e : ι → V} {f : ι → W} (h : IsSVD T s e f) (v : V) (k : ι) :
    ⟪f k, T v⟫_𝕜 = (s k : 𝕜) * ⟪e k, v⟫_𝕜 := by
  classical
  rw [h.apply_eq v, inner_sum, Finset.sum_eq_single k]
  · rw [inner_smul_right, inner_smul_right, orthonormal_iff_ite.mp h.orthonormal_right k k,
      ite_eq_left rfl, mul_one]
  · intro j _ hjk
    rw [inner_smul_right, inner_smul_right, orthonormal_iff_ite.mp h.orthonormal_right k j,
      ite_eq_right (Ne.symm hjk), mul_zero, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- An invertible {lit}`T ∈ ℒ(V)` has an SVD {lit}`T v = s₁⟨v, e₁⟩f₁ + ⋯ + sₙ⟨v, eₙ⟩fₙ` over
orthonormal bases {lit}`e`, {lit}`f` of {lit}`V` (7.100). -/
theorem exists_isSVD_orthonormalBasis (T : V →ₗ[𝕜] V) (hT : Function.Bijective T) :
    ∃ e f : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V, IsSVD T (singularValues T) e f := by
  have hne := (injective_iff_singularValues_ne_zero T).mp hT.injective
  have h : IsSVD T (singularValues T) (svdBasis T) (svdImage T) :=
    (isSVD_svdIndex T).reindex (Equiv.subtypeUnivEquiv hne).symm
  refine ⟨svdBasis T, OrthonormalBasis.mk h.orthonormal_right
    (h.orthonormal_right.linearIndependent.span_eq_top_of_card_eq_finrank'
      (Fintype.card_fin _)).ge, ?_⟩
  rwa [OrthonormalBasis.coe_mk]

omit [FiniteDimensional 𝕜 V] in
/-- General principle behind 7.99/7.101: an invertible {lit}`S` with
{lit}`⟨S v, gₖ⟩ = rₖ⟨v, eₖ⟩` for orthonormal bases {lit}`e`, {lit}`g` and all {lit}`rₖ ≠ 0`
maps the ball onto the ellipsoid {lit}`E(r₁g₁, …, rₙgₙ)`. -/
theorem image_ball_eq_ellipsoid_of_inner {n : ℕ} (S : V →ₗ[𝕜] V) (hS : Function.Bijective S)
    (e g : OrthonormalBasis (Fin n) 𝕜 V) (r : Fin n → ℝ) (hr : ∀ k, r k ≠ 0)
    (hSg : ∀ (v : V) (k), ⟪g k, S v⟫_𝕜 = (r k : 𝕜) * ⟪e k, v⟫_𝕜) :
    S '' ball = ellipsoid (𝕜 := 𝕜) (g ·) r := by
  have hkey : ∀ v : V, ∑ k, ‖⟪g k, S v⟫_𝕜‖ ^ 2 / (r k) ^ 2 = ‖v‖ ^ 2 := by
    intro v
    rw [← e.sum_sq_norm_inner_right v]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hSg v k, div_eq_iff (pow_ne_zero 2 (hr k)), norm_mul, mul_pow,
      RCLike.norm_ofReal, sq_abs, mul_comm]
  ext w
  simp only [ball, ellipsoid, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [hkey v]; exact pow_lt_one₀ (norm_nonneg v) hv two_ne_zero
  · intro hw
    obtain ⟨v, rfl⟩ := hS.surjective w
    rw [hkey v] at hw
    exact ⟨v, by nlinarith [norm_nonneg v], rfl⟩

/-! 7.99 Invertible operator takes ball to ellipsoid -/

omit [FiniteDimensional 𝕜 V] in
/-- 7.99, Axler's proof: if {lit}`T v = s₁⟨v, e₁⟩f₁ + ⋯ + sₙ⟨v, eₙ⟩fₙ` is an SVD over
orthonormal bases of {lit}`V`, then {lit}`T(B) = E(s₁f₁, …, sₙfₙ)`. -/
theorem image_ball_eq_ellipsoid (T : V →ₗ[𝕜] V) (hT : Function.Bijective T) {n : ℕ}
    {s : Fin n → ℝ} (e f : OrthonormalBasis (Fin n) 𝕜 V) (h : IsSVD T s e f) :
    T '' ball = ellipsoid (𝕜 := 𝕜) (f ·) s :=
  image_ball_eq_ellipsoid_of_inner T hT e f s (fun k => (h.pos k).ne') (inner_apply_of_isSVD h)

/-- 7.99 An invertible operator maps the ball {lit}`B` onto an ellipsoid. -/
theorem isEllipsoid_image_ball (T : V →ₗ[𝕜] V) (hT : Function.Bijective T) :
    IsEllipsoid 𝕜 (T '' ball) := by
  obtain ⟨e, f, h⟩ := exists_isSVD_orthonormalBasis T hT
  exact ⟨f, singularValues T, h.pos, image_ball_eq_ellipsoid T hT e f h⟩

/-- The diagonal stretch with {lit}`S gₖ = rₖ gₖ`, i.e. `S v = ∑ₖ rₖ ⟨v, gₖ⟩ gₖ`. -/
noncomputable def stretchOp {n : ℕ} (g : OrthonormalBasis (Fin n) 𝕜 V) (r : Fin n → ℝ) :
    V →ₗ[𝕜] V :=
  ∑ k, (r k : 𝕜) • LinearMap.smulRight (innerₛₗ 𝕜 (g k)) (g k)

omit [FiniteDimensional 𝕜 V] in
theorem stretchOp_inner {n : ℕ} (g : OrthonormalBasis (Fin n) 𝕜 V) (r : Fin n → ℝ)
    (v : V) (j : Fin n) : ⟪g j, stretchOp g r v⟫_𝕜 = (r j : 𝕜) * ⟪g j, v⟫_𝕜 := by
  rw [stretchOp]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    innerₛₗ_apply_apply, smul_smul]
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [inner_smul_right, orthonormal_iff_ite.mp g.orthonormal j j, ite_eq_left rfl, mul_one]
  · intro k _ hkj
    rw [inner_smul_right, orthonormal_iff_ite.mp g.orthonormal j k, ite_eq_right (Ne.symm hkj), mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem stretchOp_bijective {n : ℕ} (g : OrthonormalBasis (Fin n) 𝕜 V) (r : Fin n → ℝ)
    (hr : ∀ k, r k ≠ 0) : Function.Bijective (stretchOp g r) := by
  have hinj : Function.Injective (stretchOp g r) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hall : ∀ j, ⟪g j, v⟫_𝕜 = 0 := by
      intro j
      have h := stretchOp_inner g r v j
      rw [hv, inner_zero_right] at h
      rcases mul_eq_zero.mp h.symm with h1 | h1
      · exact absurd (RCLike.ofReal_eq_zero.mp h1) (hr j)
      · exact h1
    conv_lhs => rw [← g.sum_repr' v]
    exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_smul]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

theorem stretchOp_image_ball {n : ℕ} (g : OrthonormalBasis (Fin n) 𝕜 V) (r : Fin n → ℝ)
    (hr : ∀ k, r k ≠ 0) : stretchOp g r '' ball = ellipsoid (𝕜 := 𝕜) (g ·) r :=
  image_ball_eq_ellipsoid_of_inner (stretchOp g r) (stretchOp_bijective g r hr) g g r hr
    (stretchOp_inner g r)

/-- 7.101 An invertible operator maps every ellipsoid to an ellipsoid. Axler's argument:
{lit}`E(r₁g₁, …, rₙgₙ)` is the image of the ball under the stretch {lit}`S gₖ = rₖ gₖ`,
so {lit}`T(E) = (T S)(B)`, an ellipsoid by 7.99. -/
theorem IsEllipsoid.image {E : Set V} (hE : IsEllipsoid 𝕜 E) (T : V →ₗ[𝕜] V)
    (hT : Function.Bijective T) : IsEllipsoid 𝕜 (T '' E) := by
  obtain ⟨g, r, hr, rfl⟩ := hE
  have hr0 : ∀ k, r k ≠ 0 := fun k => (hr k).ne'
  have hbij : Function.Bijective (T ∘ₗ stretchOp g r) := by
    rw [LinearMap.coe_comp]; exact hT.comp (stretchOp_bijective g r hr0)
  rw [← stretchOp_image_ball g r hr0, ← Set.image_comp, ← LinearMap.coe_comp]
  exact isEllipsoid_image_ball _ hbij

/-! 7.102 Definition: {lit}`P(v₁, …, vₙ)`, parallelepiped

We fold Axler's base point {lit}`u` into the definition, so
{lit}`parallelepiped u v` is Axler's {lit}`u + P(v₁, …, vₙ)` (3.95). The
coefficients {lit}`aₖ ∈ (0,1)` are real numbers acting on {lit}`V` through the
scalar field {lit}`𝕜 ⊇ ℝ`. -/
def parallelepiped {n : ℕ} (u : V) (v : Fin n → V) : Set V :=
  {x : V | ∃ a : Fin n → ℝ, (∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) ∧ x = u + ∑ i, (a i : 𝕜) • v i}

/-! 7.103 Example: parallelepipeds — pictures illustrating 7.102, omitted. -/

variable (𝕜) in
/-- {lit}`Ω` is a *parallelepiped* in {lit}`V` (7.102): {lit}`Ω = u + P(v₁, …, vₙ)` for some
{lit}`u ∈ V` and basis {lit}`v₁, …, vₙ` of {lit}`V`. -/
def IsParallelepiped (Ω : Set V) : Prop :=
  ∃ (u : V) (v : Module.Basis (Fin (finrank 𝕜 V)) 𝕜 V), Ω = parallelepiped (𝕜 := 𝕜) u v

omit [FiniteDimensional 𝕜 V] in
/-- 7.104 {lit}`T(u + P(v₁, …, vₙ)) = T u + P(T v₁, …, T vₙ)` (by linearity). -/
theorem image_parallelepiped {n : ℕ} (T : V →ₗ[𝕜] V) (u : V) (v : Fin n → V) :
    T '' parallelepiped (𝕜 := 𝕜) u v = parallelepiped (𝕜 := 𝕜) (T u) (fun i => T (v i)) := by
  ext y
  simp only [parallelepiped, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    rw [map_add, map_sum]; simp only [map_smul]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨u + ∑ i, (a i : 𝕜) • v i, ⟨a, ha, rfl⟩, ?_⟩
    rw [map_add, map_sum]; simp only [map_smul]

omit [FiniteDimensional 𝕜 V] in
/-- 7.104 An invertible operator takes parallelepipeds to parallelepipeds: because
{lit}`T` is invertible, {lit}`T v₁, …, T vₙ` is a basis of {lit}`V`. -/
theorem IsParallelepiped.image {Ω : Set V} (hΩ : IsParallelepiped 𝕜 Ω) (T : V →ₗ[𝕜] V)
    (hT : Function.Bijective T) : IsParallelepiped 𝕜 (T '' Ω) := by
  obtain ⟨u, v, rfl⟩ := hΩ
  refine ⟨T u, v.map (LinearEquiv.ofBijective T hT), ?_⟩
  rw [image_parallelepiped]
  congr 1

/-! 7.105 Definition: box

A *box* {lit}`u + P(r₁ e₁, …, rₙ eₙ)` is a parallelepiped whose defining edges are
positive multiples of an orthonormal basis. We express it as
{lit}`parallelepiped u (fun k => (rₖ : 𝕜) • e k)`. (7.106 gives pictures, omitted.) -/
def box {n : ℕ} (u : V) (r : Fin n → ℝ) (e : OrthonormalBasis (Fin n) 𝕜 V) : Set V :=
  parallelepiped (𝕜 := 𝕜) u (fun i => (r i : 𝕜) • e i)

variable (𝕜) in
/-- {lit}`Ω` is a *box* in {lit}`V` (7.105): {lit}`Ω = u + P(r₁e₁, …, rₙeₙ)` for some
{lit}`u ∈ V`, positive {lit}`r₁, …, rₙ` and orthonormal basis {lit}`e₁, …, eₙ` of {lit}`V`. -/
def IsBox (Ω : Set V) : Prop :=
  ∃ (u : V) (r : Fin (finrank 𝕜 V) → ℝ) (e : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V),
    (∀ i, 0 < r i) ∧ Ω = box u r e

omit [FiniteDimensional 𝕜 V] in
/-- 7.107 Every invertible operator takes some boxes to boxes: if
{lit}`T v = s₁⟨v, e₁⟩f₁ + ⋯ + sₙ⟨v, eₙ⟩fₙ` with orthonormal bases {lit}`e`, {lit}`f` — used
only through {lit}`T eₖ = sₖ fₖ` ({name}`LADR.Section_7E.IsSVD.apply_left`) — then {lit}`T`
maps the box {lit}`u + P(r₁e₁, …, rₙeₙ)` onto the box {lit}`Tu + P(r₁s₁f₁, …, rₙsₙfₙ)`. -/
theorem image_box {n : ℕ} (T : V →ₗ[𝕜] V) (e f : OrthonormalBasis (Fin n) 𝕜 V) (s : Fin n → ℝ)
    (hT : ∀ k, T (e k) = (s k : 𝕜) • f k) (u : V) (r : Fin n → ℝ) :
    T '' box u r e = box (T u) (r * s) f := by
  have hedge : (fun i => T ((r i : 𝕜) • e i)) = fun i => (((r * s) i : ℝ) : 𝕜) • f i := by
    funext i
    rw [map_smul, hT, smul_smul, Pi.mul_apply, RCLike.ofReal_mul]
  rw [box, box, image_parallelepiped, hedge]

/-- 7.107 Every invertible operator takes some boxes to boxes: with {lit}`e` from an SVD of
{lit}`T`, every box {lit}`u + P(r₁e₁, …, rₙeₙ)` is mapped onto a box. -/
theorem exists_isBox_image (T : V →ₗ[𝕜] V) (hT : Function.Bijective T) :
    ∃ e : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V, ∀ (u : V) (r : Fin (finrank 𝕜 V) → ℝ),
      (∀ i, 0 < r i) → IsBox 𝕜 (T '' box u r e) := by
  obtain ⟨e, f, h⟩ := exists_isSVD_orthonormalBasis T hT
  exact ⟨e, fun u r hr => ⟨T u, r * singularValues T, f, fun i => mul_pos (hr i) (h.pos i),
    image_box T e f _ h.apply_left u r⟩⟩

/-! # Volume via Singular Values -/

/-! 7.108 Definition: volume of a box, 7.109 Definition: volume, 7.110 Example, 7.111

Axler's volume (7.108–7.109) is deliberately informal (approximation by boxes), so
7.108–7.110 stay in prose. 7.111, {lit}`volume T(Ω) = (s₁ ⋯ sₙ)(volume Ω)` for invertible
{lit}`T` on a real space, is proved with Haar measure in 9C as
{lit}`LADR.Section_9C.volume_image_eq_prod_singularValues`. -/

/-! # Properties of an Operator as Determined by Its Eigenvalues

The chapter closes with an (unnumbered) summary table: for a normal operator on a
complex inner product space, each listed property (invertible, self-adjoint, skew,
orthogonal projection, positive, unitary, norm {lit}`< 1`) holds iff all eigenvalues
lie in the indicated subset of {lit}`ℂ`. The last row uses 7.88(a) (norm = largest
singular value) together with Section 7E Exercise 7 (singular values of a normal
operator are the absolute values of its eigenvalues). These equivalences are spread
across Sections 7A–7E; no new numbered result appears, so nothing is formalized
here. -/

/-! # Exercises 7F -/

/-- 7F.1 Reverse triangle inequality: {lit}`| ‖S‖ − ‖T‖ | ≤ ‖S − T‖`. -/
theorem exercise_7F_1 (S T : V →ₗ[𝕜] W) : |opNorm S - opNorm T| ≤ opNorm (S - T) := by
  -- we already proved ‖S + T‖ ≤ ‖S‖ + ‖T‖
  -- so ‖S‖ ≤ ‖S - T‖ + ‖T‖ thus ‖S‖ - ‖T‖ ≤ ‖S - T‖
  -- ‖T‖ ≤ ‖T - S‖ + ‖S‖ thus ‖T‖ - ‖S‖ ≤ ‖S - T‖ (using ‖S - T‖ = |-1| * ‖T - S‖ = ‖T - S‖)
  -- thus |‖S‖ - ‖T‖| ≤ ‖S - T‖
  have h1 : opNorm S ≤ opNorm (S - T) + opNorm T := by
    simpa using opNorm_add_le (S - T) T
  have hsymm : opNorm (T - S) = opNorm (S - T) := by
    rw [show T - S = (-1 : 𝕜) • (S - T) by rw [neg_one_smul, neg_sub], opNorm_smul, norm_neg,
      norm_one, one_mul]
  have h2 : opNorm T ≤ opNorm (S - T) + opNorm S := by
    simpa [hsymm] using opNorm_add_le (T - S) S
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- 7F.2, common step: if {lit}`V ≠ 0` has an orthonormal basis of eigenvectors of
{lit}`T`, then {lit}`‖T‖ = max{|λ| : λ eigenvalue of T}`. -/
theorem isGreatest_opNorm_of_orthonormalBasis [Nontrivial V] {n : ℕ}
    (b : OrthonormalBasis (Fin n) 𝕜 V) (T : V →ₗ[𝕜] V) (μ : Fin n → 𝕜)
    (hb : ∀ i, T (b i) = μ i • b i) :
    IsGreatest {r : ℝ | ∃ μ : 𝕜, HasEigenvalue T μ ∧ ‖μ‖ = r} (opNorm T) := by
  -- 7.90: ‖T‖ = max |μᵢ|, attained at some i since n ≠ 0 (V ≠ 0)
  have := b.toBasis.index_nonempty
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖μ i‖)
  refine ⟨⟨μ i, Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hb i),
      b.orthonormal.ne_zero i⟩), by rw [hi, opNorm_eq_iSup_norm_eigenvalues b T μ hb]⟩, ?_⟩
  -- every eigenvalue λ, with eigenvector v: ‖λ‖ ‖v‖ = ‖T v‖ ≤ ‖T‖ ‖v‖ (7.89)
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨v, hv⟩ := hγ.exists_hasEigenvector
  have h := opNorm_apply_le T v
  rw [hv.apply_eq_smul, norm_smul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hv.2)

/-- 7F.2 For self-adjoint {lit}`T`, {lit}`‖T‖ = max{|λ| : λ eigenvalue of T}`. ({lit}`V ≠ 0`
so that the maximum exists.) -/
theorem exercise_7F_2 [Nontrivial V] (T : V →ₗ[𝕜] V) (hT : LinearMap.IsSymmetric T) :
    IsGreatest {r : ℝ | ∃ μ : 𝕜, HasEigenvalue T μ ∧ ‖μ‖ = r} (opNorm T) := by
  -- we proved that there exists an orthonormal basis of eigenvectors, ‖T‖ = max |λ|
  -- so by applying the spectral theorem we know symmetric is equivalent.
  obtain ⟨n, e, μ, he⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors T hT
  exact isGreatest_opNorm_of_orthonormalBasis e T _ he

/-- 7F.2 The same for normal {lit}`T` over {lit}`ℂ`. -/
theorem exercise_7F_2_normal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : E →ₗ[ℂ] E) (hT : IsStarNormal T) :
    IsGreatest {r : ℝ | ∃ μ : ℂ, HasEigenvalue T μ ∧ ‖μ‖ = r} (opNorm T) := by
  -- same by using the spectral ℂ
  obtain ⟨n, e, he⟩ := LADR.Section_7B.complex_spectral T hT
  exact isGreatest_opNorm_of_orthonormalBasis e T _ he

/-- 7F.3 {lit}`‖T v‖ = ‖T‖ ‖v‖ ⟺ T* T v = ‖T‖² v`. -/
theorem exercise_7F_3 (T : V →ₗ[𝕜] W) (v : V) :
    ‖T v‖ = opNorm T * ‖v‖ ↔
      (T∗ ∘ₗ T) v = ((opNorm T ^ 2 : ℝ) : 𝕜) • v := by
  -- Use SVD for T = ∑i si ⟪v, ei⟫ fi (extending ei to full basis of V)
  -- then ‖T v‖^2 = ∑i si^2 |⟪v, ei⟫|^2
  -- ‖T‖ = max si, and ‖v‖^2 = ∑i |⟪v, ei⟫|^2
  -- so first condition is equivalent to ⟪v, ei⟫ = 0 for all i with si < max si.
  -- in SVD T∗ T v = ∑i si^2 ⟪v, ei⟫ ei
  -- and ‖T‖² v = (max si)^2 ∑i ⟪v, ei⟫ ei (since ei is a basis)
  -- so the second condition is also ⟪v, ei⟫ = 0 for all i with si < max si.
  have hnorm := norm_apply_sq_eq_sum T v
  have hs0 := singularValues_nonneg T
  have hsM := singularValues_le_opNorm T
  have hM0 := opNorm_nonneg T
  have hTT := adjComp_apply_svdBasis T
  set e := svdBasis T
  set s := singularValues T
  set M := opNorm T
  -- ‖T v‖² = M² ‖v‖² ⟺ ∑ (M² − sᵢ²) |⟪v, eᵢ⟫|² = 0, each term ≥ 0 since sᵢ ≤ M
  have hL : ‖T v‖ = M * ‖v‖ ↔ ∀ i, ⟪e i, v⟫_𝕜 = 0 ∨ s i = M := by
    have hdiff : (M * ‖v‖) ^ 2 - ‖T v‖ ^ 2 = ∑ i, (M ^ 2 - s i ^ 2) * ‖⟪e i, v⟫_𝕜‖ ^ 2 := by
      rw [hnorm, mul_pow, LADR.Section_6B.parseval e v, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (sub_mul _ _ _).symm
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _)), eq_comm, ← sub_eq_zero,
      hdiff, Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg
      (sub_nonneg.mpr (pow_le_pow_left₀ (hs0 i) (hsM i) 2)) (sq_nonneg _)]
    refine forall_congr' fun i => ?_
    rw [mul_eq_zero, sub_eq_zero, sq_eq_sq₀ hM0 (hs0 i), pow_eq_zero_iff two_ne_zero,
      norm_eq_zero, or_comm]
    exact ⟨fun h => (h (Finset.mem_univ i)).imp_right Eq.symm, fun h _ => h.imp_right Eq.symm⟩
  -- T∗T v − M² v = ∑ (sᵢ² − M²) ⟪v, eᵢ⟫ eᵢ, zero iff every coefficient is
  have hR : (T∗ ∘ₗ T) v = ((M ^ 2 : ℝ) : 𝕜) • v ↔ ∀ i, ⟪e i, v⟫_𝕜 = 0 ∨ s i = M := by
    have h1 : (T∗ ∘ₗ T) v = ∑ i, (((s i ^ 2 : ℝ) : 𝕜) * ⟪e i, v⟫_𝕜) • e i := by
      conv_lhs => rw [← e.sum_repr' v]
      simp only [map_sum, map_smul, hTT, smul_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    have h2 : ((M ^ 2 : ℝ) : 𝕜) • v = ∑ i, (((M ^ 2 : ℝ) : 𝕜) * ⟪e i, v⟫_𝕜) • e i := by
      conv_lhs => rw [← e.sum_repr' v]
      simp only [Finset.smul_sum, smul_smul]
    have hc : ∀ i, (((s i ^ 2 : ℝ) : 𝕜) - ((M ^ 2 : ℝ) : 𝕜)) * ⟪e i, v⟫_𝕜 = 0 ↔
        ⟪e i, v⟫_𝕜 = 0 ∨ s i = M := fun i => by
      rw [mul_eq_zero, sub_eq_zero, RCLike.ofReal_inj, sq_eq_sq₀ (hs0 i) hM0, or_comm]
    rw [h1, h2, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [← sub_smul, ← sub_mul]
    constructor
    · exact fun h i => (hc i).mp
        (Fintype.linearIndependent_iff.mp e.orthonormal.linearIndependent _ h i)
    · exact fun h => Finset.sum_eq_zero fun i _ => by rw [(hc i).mpr (h i), zero_smul]
  rw [hL, hR]

/-- 7F.4 If {lit}`‖T v‖ = ‖T‖ ‖v‖` and {lit}`⟨u, v⟩ = 0`, then
{lit}`⟨T u, T v⟩ = 0`. -/
theorem exercise_7F_4 (T : V →ₗ[𝕜] W) (v : V) (hv : ‖T v‖ = opNorm T * ‖v‖)
    (u : V) (huv : ⟪u, v⟫_𝕜 = 0) : ⟪T u, T v⟫_𝕜 = 0 := by
  -- ⟪T u, T v⟫ = ⟪u, T∗T v⟫ = M² ⟪u, v⟫ = 0. (by using ex3.)
  rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, (exercise_7F_3 T v).mp hv,
    inner_smul_right, huv, mul_zero]

/-- 7F.5 Submultiplicativity: for {lit}`T ∈ ℒ(V, U)` and {lit}`S ∈ ℒ(U, W)`,
{lit}`‖S T‖ ≤ ‖S‖ ‖T‖`. -/
theorem exercise_7F_5 {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
    [FiniteDimensional 𝕜 U] (T : V →ₗ[𝕜] U) (S : U →ₗ[𝕜] W) :
    opNorm (S ∘ₗ T) ≤ opNorm S * opNorm T := by
  -- take some v, ‖STv‖ ≤ ‖S‖ ‖Tv‖ ≤ ‖S‖ ‖T‖ ‖v‖
  refine (opNorm_le_iff (mul_nonneg (opNorm_nonneg S) (opNorm_nonneg T))).mpr fun v => ?_
  rw [mul_assoc]
  exact (opNorm_apply_le S (T v)).trans
    (mul_le_mul_of_nonneg_left (opNorm_apply_le T v) (opNorm_nonneg S))

universe u in
/-- 7F.6 Prove or give a counterexample: if {lit}`S, T ∈ ℒ(V)`, then {lit}`‖ST‖ = ‖TS‖`. -/
def exercise_7F_6 (𝕜 : Type u) [RCLike 𝕜] :
    Decidable (∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
      [FiniteDimensional 𝕜 V] (S T : V →ₗ[𝕜] V), opNorm (S ∘ₗ T) = opNorm (T ∘ₗ S)) := by
  -- use S = (0 1; 0 0) and T = (1 0; 0 0)
  -- then ST = (0 0; 0 0) and TS = (0 1; 0 0)
  -- all singular values of ST are 0, so ‖ST‖ = 0
  -- (TS)∗ (TS) = (0 0; 0 1), which is diagonal with eigenvalues 0 and 1, hence
  -- these are the singular values of TS, so ‖TS‖ = 1.
  apply isFalse
  intro h
  let S : EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    Matrix.toEuclideanLin !![0, 1; 0, 0]
  let T : EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    Matrix.toEuclideanLin !![1, 0; 0, 0]
  have hST : S ∘ₗ T = 0 := by
    ext x i
    fin_cases i <;> simp [S, T, Matrix.toLpLin_apply, dotProduct]
  have hTS : T ∘ₗ S ≠ 0 := by
    intro h0
    have := congrArg (fun A => A (EuclideanSpace.single 1 1) 0) h0
    simp [S, T, Matrix.toLpLin_apply, dotProduct] at this
  exact hTS (opNorm_eq_zero.mp ((h _ S T).symm.trans (opNorm_eq_zero.mpr hST)))

/-- 7F.7 {lit}`d(S, T) = ‖S − T‖` is a metric on {lit}`ℒ(V, W)`. -/
theorem exercise_7F_7 :
    (∀ S T : V →ₗ[𝕜] W, opNorm (S - T) = 0 ↔ S = T) ∧
      (∀ S T : V →ₗ[𝕜] W, opNorm (S - T) = opNorm (T - S)) ∧
      (∀ S T R : V →ₗ[𝕜] W, opNorm (S - R) ≤ opNorm (S - T) + opNorm (T - R)) := by
  -- 1) we proved ‖T‖ = 0 iff T = 0, so ‖S - T‖ = 0 iff S = T.
  -- 2) we proved ‖S - T‖ = |-1| ‖T - S‖ = ‖T - S‖.
  -- 3) apply the triangle inequality to (S - T) + (T - R) = S - R.
  refine ⟨?_, ?_, ?_⟩
  · intro S T
    rw [opNorm_eq_zero, sub_eq_zero]
  · intro S T
    rw [show S - T = (-1 : 𝕜) • (T - S) by rw [neg_one_smul, neg_sub], opNorm_smul, norm_neg,
      norm_one, one_mul]
  · intro S T R
    calc
      opNorm (S - R) = opNorm ((S - T) + (T - R)) := by congr 1; abel
      _ ≤ opNorm (S - T) + opNorm (T - R) := opNorm_add_le _ _

/-- 7F.8(a) If {lit}`‖I − T‖ < 1`, then {lit}`T` is invertible. -/
theorem exercise_7F_8a (T : V →ₗ[𝕜] V) (h : opNorm (1 - T) < 1) :
    Function.Bijective T := by
  -- for all v ≠ 0, ‖(I - T) v‖ ≤ ‖I - T‖ ‖v‖ < ‖v‖
  -- so ‖v - Tv‖ < ‖v‖, hence Tv ≠ 0 for v ≠ 0. Thus T is injective.
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv0
    -- if T v = 0 then ‖v‖ = ‖(I - T) v‖ ≤ ‖I - T‖ ‖v‖ < ‖v‖
    have h1 := opNorm_apply_le (1 - T) v
    rw [LinearMap.sub_apply, hv, sub_zero, Module.End.one_apply] at h1
    have h2 := mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hv0)
    linarith
  -- injective operators on finite-dimensional spaces are invertible (3.65)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- 7F.8(b) If {lit}`S` is invertible and {lit}`‖S − T‖ < 1/‖S⁻¹‖`, then {lit}`T`
is invertible. -/
theorem exercise_7F_8b (S : V ≃ₗ[𝕜] V) (T : V →ₗ[𝕜] V)
    (h : opNorm ((S : V →ₗ[𝕜] V) - T) < 1 / opNorm (S.symm : V →ₗ[𝕜] V)) :
    Function.Bijective T := by
  -- 1 > ‖S⁻¹‖ ‖S - T‖ ≥ ‖I - S⁻¹T‖ (using ex5) then by a) S⁻¹T is invertible.
  -- but composing invertable maps is invertable, so SS⁻¹T = T is invertable too.
  have hpos : 0 < opNorm (S.symm : V →ₗ[𝕜] V) := by
    have := (opNorm_nonneg _).trans_lt h
    rcases (opNorm_nonneg (S.symm : V →ₗ[𝕜] V)).eq_or_lt with h0 | h0
    · rw [← h0, div_zero] at this; exact absurd this (lt_irrefl 0)
    · exact h0
  have hI : (1 : V →ₗ[𝕜] V) - (S.symm : V →ₗ[𝕜] V) ∘ₗ T =
      (S.symm : V →ₗ[𝕜] V) ∘ₗ ((S : V →ₗ[𝕜] V) - T) := by
    ext v; simp
  have hlt : opNorm ((1 : V →ₗ[𝕜] V) - (S.symm : V →ₗ[𝕜] V) ∘ₗ T) < 1 := by
    rw [hI]
    calc _ ≤ opNorm (S.symm : V →ₗ[𝕜] V) * opNorm ((S : V →ₗ[𝕜] V) - T) := exercise_7F_5 _ _
      _ < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hpos).mp h
  have hT : (T : V → V) = S ∘ ((S.symm : V →ₗ[𝕜] V) ∘ₗ T) := by
    funext v; simp
  rw [hT]
  exact S.bijective.comp (exercise_7F_8a _ hlt)

/-- If {lit}`T eᵢ = sᵢ fᵢ` on an orthonormal basis {lit}`e` of {lit}`V`, with {lit}`f`
orthonormal and {lit}`s₁ ≥ ⋯ ≥ sₙ ≥ 0`, then the {lit}`sᵢ` are the singular values of
{lit}`T`: {lit}`⟨T* T eᵢ, eⱼ⟩ = ⟨T eᵢ, T eⱼ⟩`, so {lit}`T* T eᵢ = sᵢ² eᵢ`. -/
theorem singularValues_eq_of_orthonormalBasis {T : V →ₗ[𝕜] W} {s : Fin (finrank 𝕜 V) → ℝ}
    (hs0 : ∀ i, 0 ≤ s i) (hs : Antitone s) (e : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V)
    {f : Fin (finrank 𝕜 V) → W} (hf : Orthonormal 𝕜 f) (hT : ∀ i, T (e i) = (s i : 𝕜) • f i) :
    singularValues T = s := by
  classical
  have hd : Antitone fun i => s i ^ 2 := fun i j hij => pow_le_pow_left₀ (hs0 j) (hs hij) 2
  have hb : ∀ i, (T∗ ∘ₗ T) (e i) = ((s i ^ 2 : ℝ) : 𝕜) • e i := fun i => by
    have hij : ∀ j, ⟪e j, (T∗ ∘ₗ T) (e i)⟫_𝕜 = if j = i then ((s i ^ 2 : ℝ) : 𝕜) else 0 := by
      intro j
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, hT, hT, inner_smul_left,
        inner_smul_right, orthonormal_iff_ite.mp hf j i, RCLike.conj_ofReal]
      split_ifs with h
      · subst h; push_cast; ring
      · rw [mul_zero, mul_zero]
    conv_lhs => rw [← e.sum_repr' ((T∗ ∘ₗ T) (e i))]
    simp only [hij, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have := ofFn_singularValues_of_orthonormalBasis T e _ hd hb
  simp only [Real.sqrt_sq (hs0 _)] at this
  exact List.ofFn_injective this

/-- 7F.9 Every operator is a limit of invertible operators: for every {lit}`ε > 0`
there is an invertible {lit}`S` with {lit}`0 < ‖T − S‖ < ε`. -/
theorem exercise_7F_9 [Nontrivial V] (T : V →ₗ[𝕜] V) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : V →ₗ[𝕜] V, Function.Bijective S ∧ 0 < opNorm (T - S) ∧ opNorm (T - S) < ε := by
  -- take T's SVD decomposition, extend ei and fi to orthonormal bases of V
  -- Let S have the same SVD, but all singular values add ε/2.
  -- So the singular values of T - S are all equal to ε/2, so ‖T - S‖ = ε/2 < ε.
  set e := svdBasis T
  set s := singularValues T
  have hε2 := half_pos hε
  -- extend the fᵢ with sᵢ ≠ 0 to an orthonormal basis f of V (as in 7.93)
  have horth : Orthonormal 𝕜
      (Set.domRestrict {i | singularValues T i ≠ 0} (svdImage T)) := svdImage_orthonormal T
  obtain ⟨f, hf⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin _).symm
  -- T eᵢ = sᵢ fᵢ for every i (both sides vanish when sᵢ = 0)
  have hTe : ∀ i, T (e i) = (s i : 𝕜) • f i := by
    intro i
    by_cases h : s i = 0
    · rw [h, RCLike.ofReal_zero, zero_smul]
      exact norm_eq_zero.mp (by rw [norm_image_svdBasis]; exact h)
    · rw [hf i h]; exact svdBasis_image_eq T i
  -- S has the SVD S eᵢ = (sᵢ + ε/2) fᵢ
  set S := e.toBasis.constr 𝕜 (fun i => ((s i + ε / 2 : ℝ) : 𝕜) • f i) with hSdef
  have hSe : ∀ i, S (e i) = ((s i + ε / 2 : ℝ) : 𝕜) • f i := by
    intro i
    have h : S (e.toBasis i) = ((s i + ε / 2 : ℝ) : 𝕜) • f i := by rw [hSdef]; simp
    rwa [OrthonormalBasis.coe_toBasis] at h
  have hspos : ∀ i, 0 < s i + ε / 2 := fun i =>
    add_pos_of_nonneg_of_pos (singularValues_nonneg T i) hε2
  -- the singular values of S are sᵢ + ε/2 > 0, so S is injective (7.68(a))
  have hSsv := singularValues_eq_of_orthonormalBasis (s := fun i => s i + ε / 2)
    (fun i => (hspos i).le) (fun _ _ hij => by linarith [singularValues_antitone T hij])
    e f.orthonormal hSe
  have hinj : Function.Injective S := (injective_iff_singularValues_ne_zero S).mpr fun i => by
    rw [hSsv]; exact (hspos i).ne'
  -- T - S has SVD (T - S) eᵢ = (ε/2) (-fᵢ), so all its singular values are ε/2
  have hnegf : Orthonormal 𝕜 fun i => -f i := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_neg_neg]
    exact orthonormal_iff_ite.mp f.orthonormal i j
  have hTSe : ∀ i, (T - S) (e i) = ((ε / 2 : ℝ) : 𝕜) • -f i := by
    intro i
    rw [LinearMap.sub_apply, hTe, hSe, ← sub_smul, smul_neg, ← neg_smul]
    congr 1
    push_cast
    ring
  have hTSsv := singularValues_eq_of_orthonormalBasis (fun _ => hε2.le) (fun _ _ _ => le_rfl)
    e hnegf hTSe
  -- ‖T - S‖ is the largest singular value (7.88(a)), i.e. ε/2
  have hTS : opNorm (T - S) = ε / 2 := by
    have : Nonempty (Fin (finrank 𝕜 V)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
    rw [opNorm_eq_iSup_singularValues, hTSsv, ciSup_const]
  exact ⟨S, ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩, by rw [hTS]; exact hε2,
    by rw [hTS]; exact half_lt_self hε⟩

/-- 7F.10 If {lit}`dim V > 1` and {lit}`T` is not invertible, {lit}`T` is a limit of
non-invertible operators. -/
theorem exercise_7F_10 (h : 1 < finrank 𝕜 V) (T : V →ₗ[𝕜] V)
    (hni : ¬ Function.Bijective T) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : V →ₗ[𝕜] V, ¬ Function.Bijective S ∧ 0 < opNorm (T - S) ∧ opNorm (T - S) < ε := by
  -- same as 9, but keep one of the zero singular values as zero (which needs dim V > 1)
  -- the rest get ε/2 added to their singular values.
  set e := svdBasis T
  set s := singularValues T
  have hε2 := half_pos hε
  let last : Fin (finrank 𝕜 V) := ⟨finrank 𝕜 V - 1, by omega⟩
  -- T is not injective, so some sᵢ = 0 (7.68(a)); the smallest one, s_last, is then 0
  have hlast : s last = 0 := by
    have hni' : ¬ Function.Injective T := fun hi =>
      hni ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
    rw [injective_iff_singularValues_ne_zero] at hni'
    simp only [not_forall, not_not] at hni'
    obtain ⟨i, hi⟩ := hni'
    refine le_antisymm ?_ (singularValues_nonneg T _)
    rw [← hi]
    exact singularValues_antitone T (Fin.le_def.mpr (by simp only [last]; omega))
  -- extend the fᵢ with sᵢ ≠ 0 to an orthonormal basis f of V (as in 7.93)
  have horth : Orthonormal 𝕜
      (Set.domRestrict {i | singularValues T i ≠ 0} (svdImage T)) := svdImage_orthonormal T
  obtain ⟨f, hf⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin _).symm
  have hTe : ∀ i, T (e i) = (s i : 𝕜) • f i := by
    intro i
    by_cases h : s i = 0
    · rw [h, RCLike.ofReal_zero, zero_smul]
      exact norm_eq_zero.mp (by rw [norm_image_svdBasis]; exact h)
    · rw [hf i h]; exact svdBasis_image_eq T i
  -- δᵢ = ε/2, except δ_last = 0; S has the SVD S eᵢ = (sᵢ + δᵢ) fᵢ
  set δ : Fin (finrank 𝕜 V) → ℝ := fun i => if i = last then 0 else ε / 2 with hδ
  set S := e.toBasis.constr 𝕜 (fun i => ((s i + δ i : ℝ) : 𝕜) • f i) with hSdef
  have hSe : ∀ i, S (e i) = ((s i + δ i : ℝ) : 𝕜) • f i := by
    intro i
    have h : S (e.toBasis i) = ((s i + δ i : ℝ) : 𝕜) • f i := by rw [hSdef]; simp
    rwa [OrthonormalBasis.coe_toBasis] at h
  -- S e_last = 0, so S is not invertible
  have hnotinj : ¬ Function.Injective S := fun hinj =>
    e.orthonormal.ne_zero last (hinj (by rw [hSe, map_zero, hlast]; simp [δ]))
  -- T - S has SVD (T - S) eᵢ = δᵢ (-fᵢ), so its singular values are δ (ε/2, …, ε/2, 0)
  have hnegf : Orthonormal 𝕜 fun i => -f i := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_neg_neg]
    exact orthonormal_iff_ite.mp f.orthonormal i j
  have hTSe : ∀ i, (T - S) (e i) = ((δ i : ℝ) : 𝕜) • -f i := by
    intro i
    rw [LinearMap.sub_apply, hTe, hSe, ← sub_smul, smul_neg, ← neg_smul]
    congr 1
    push_cast
    ring
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => by simp only [δ]; split_ifs <;> linarith
  have hδanti : Antitone δ := by
    intro i j hij
    simp only [δ]
    split_ifs with hj hi hi
    · exact le_rfl
    · exact hε2.le
    · exact absurd (Fin.ext (by rw [Fin.le_def] at hij; simp only [last, Fin.ext_iff] at hi ⊢; omega)) hj
    · exact le_rfl
  have hTSsv := singularValues_eq_of_orthonormalBasis hδ0 hδanti e hnegf hTSe
  -- ‖T - S‖ = max δᵢ = ε/2, attained at i = 0 ≠ last since dim V > 1 (7.88(a))
  have hTS : opNorm (T - S) = ε / 2 := by
    rw [opNorm_eq_iSup_singularValues, hTSsv]
    have h0 : δ ⟨0, by omega⟩ = ε / 2 := by
      simp only [δ, last, Fin.ext_iff]
      exact ite_eq_right (by omega)
    have : Nonempty (Fin (finrank 𝕜 V)) := ⟨⟨0, by omega⟩⟩
    apply le_antisymm
    · exact ciSup_le fun i => by simp only [δ]; split_ifs <;> linarith
    · exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ h0.ge
  exact ⟨S, fun hb => hnotinj hb.1, by rw [hTS]; exact hε2, by rw [hTS]; exact half_lt_self hε⟩

/-- 7F.11 Over {lit}`ℂ`, every operator is a limit of diagonalizable operators. -/
theorem exercise_7F_11 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : E →ₗ[ℂ] E) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : E →ₗ[ℂ] E, Section_5D.IsDiagonalizable S ∧ 0 < opNorm (T - S) ∧ opNorm (T - S) < ε := by
  -- use Schur's theorem to find an orthonormal basis in which T is upper triangular
  -- in that basis construct S as T + diag(a1, a2, ..., an)
  -- s.t. a1, a2, ..., are chosen in the range (0, ε/2) s.t. T + diag(a) has distinct
  -- diagonal entries. This can be done because there are only finitely many diagonal entries
  -- and we can always choose distinct values in the range (0, ε/2).
  -- thus S - T = diag(a) but since the basis is orthonormal, ‖S - T‖ = max |aᵢ| < ε/2
  -- finally we need to show that S is diagonalizable, but it is upper triangular
  -- with distinct diagonal entries, so it is diagonalizable (earlier theorem).
  obtain ⟨n, e, he, hT⟩ := LADR.Section_6B.exists_orthonormal_upperTriangular_complex T
  set A := LADR.Section_3C.matrixOf he he T
  -- aᵢ = c (i + 1) with c > 0 small, avoiding the finitely many c that make two diagonal
  -- entries of T + diag(a) equal: λᵢ + aᵢ = λⱼ + aⱼ forces c = (λᵢ - λⱼ) / (j - i)
  set g : Fin n × Fin n → ℝ := fun p =>
    ((A p.1 p.1 - A p.2 p.2) / (((p.2 : ℕ) : ℂ) - ((p.1 : ℕ) : ℂ))).re
  obtain ⟨c, hc, hcg⟩ := (Set.Ioo_infinite (show (0 : ℝ) < ε / (2 * (n + 1)) by positivity)
    ).exists_notMem_finset (Finset.univ.image g)
  set a : Fin n → ℝ := fun i => c * ((i : ℕ) + 1)
  have ha0 : ∀ i, 0 < a i := fun i => by have := hc.1; simp only [a]; positivity
  have haε : ∀ i, a i < ε / 2 := fun i => by
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ n + 1 := by have := i.isLt; norm_cast; omega
    have h2 := hc.2
    rw [lt_div_iff₀ (by positivity)] at h2
    calc a i ≤ c * (n + 1) := mul_le_mul_of_nonneg_left h1 hc.1.le
      _ < ε / 2 := by linarith
  -- D = diag(a) in the basis e, S = T + D
  set D := e.toBasis.constr ℂ (fun i => ((a i : ℝ) : ℂ) • e i) with hDdef
  have hDe : ∀ i, D (e i) = ((a i : ℝ) : ℂ) • e i := by
    intro i
    have h : D (e.toBasis i) = ((a i : ℝ) : ℂ) • e i := by rw [hDdef]; simp
    rwa [OrthonormalBasis.coe_toBasis] at h
  set S := T + D
  -- the matrix of S is A + diag(a): still upper triangular, with diagonal λₖ + aₖ
  have hrepr : ∀ j k, he.toModuleBasis.repr (e k) j = if k = j then 1 else 0 := by
    intro j k
    rw [← he.toModuleBasis_apply k, Module.Basis.repr_self, Finsupp.single_apply]
  have hS : ∀ j k, LADR.Section_3C.matrixOf he he S j k =
      A j k + if k = j then ((a k : ℝ) : ℂ) else 0 := by
    intro j k
    rw [LADR.Section_3C.matrixOf_apply, LinearMap.add_apply, map_add, hDe, map_smul,
      Finsupp.add_apply, Finsupp.smul_apply, hrepr, ← LADR.Section_3C.matrixOf_apply he he T j k]
    split_ifs <;> simp [A]
  have hUT : LADR.Section_5C.IsUpperTriangular (LADR.Section_3C.matrixOf he he S) :=
    fun j k hkj => by rw [hS, hT j k hkj, ite_eq_right (ne_of_lt hkj), zero_add]
  -- the eigenvalues of S are the diagonal entries μₖ = λₖ + aₖ (5.41), which are distinct
  set μ : Fin n → ℂ := fun k => A k k + ((a k : ℝ) : ℂ)
  have hev : ∀ k, HasEigenvalue S (μ k) := fun k =>
    (LADR.Section_5C.isEigenvalue_iff_diag he S hUT _).mpr ⟨k, by rw [hS, ite_eq_left rfl]⟩
  have hμinj : Function.Injective μ := by
    intro i j hij
    by_contra hne
    have hji : ((j : ℕ) : ℂ) - ((i : ℕ) : ℂ) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast fun (h : (j : ℕ) = (i : ℕ)) => hne (Fin.ext h.symm)
    have hq : (A i i - A j j) / (((j : ℕ) : ℂ) - ((i : ℕ) : ℂ)) = (c : ℂ) := by
      rw [div_eq_iff hji]
      simp only [μ, a] at hij
      push_cast at hij
      linear_combination hij
    exact hcg (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, by
      simp only [g, hq, Complex.ofReal_re]⟩)
  -- n = dim E distinct eigenvalues, so S is diagonalizable (5.58)
  have hn : finrank ℂ E = n := by simpa using Module.finrank_eq_card_basis e.toBasis
  have hdiag : Section_5D.IsDiagonalizable S :=
    LADR.Section_5D.isDiagonalizable_of_card_eigenvalues S (μ ∘ Fin.cast hn)
      (hμinj.comp (Fin.cast_injective hn)) (fun k => hev _)
  -- T - S = -D, and D is diagonal in an orthonormal basis, so ‖T - S‖ = max aᵢ (7.90)
  have := e.toBasis.index_nonempty
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖((a i : ℝ) : ℂ)‖)
  have hTS : opNorm (T - S) = a i₀ := by
    rw [show T - S = (-1 : ℂ) • D by simp [S], opNorm_smul, norm_neg, norm_one, one_mul,
      opNorm_eq_iSup_norm_eigenvalues e D _ hDe, ← hi₀, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (ha0 i₀)]
  exact ⟨S, hdiag, by rw [hTS]; exact ha0 i₀, by rw [hTS]; linarith [haε i₀]⟩

/-- 7F.12 For a positive operator {lit}`T`, {lit}`‖√T‖ = √‖T‖`. -/
theorem exercise_7F_12 {T : V →ₗ[𝕜] V} (hT : T.IsPositive) :
    opNorm (sqrt T) = Real.sqrt (opNorm T) := by
  -- using SVD definition, singular values of √T are the square roots of the singular values of T
  -- so max √si = √(max si) which gives the desired equality of operator norms.
  have hms := singularValues_sqrt_sq T hT
  -- each s(T)ᵢ is some s(√T)ⱼ², and each s(√T)ⱼ² is some s(T)ᵢ
  have hmem : ∀ i, ∃ j, singularValues (sqrt T) j ^ 2 = singularValues T i := fun i => by
    have : singularValues T i ∈ Multiset.map (singularValues T) Finset.univ.val :=
      Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [← hms] at this
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp this
    exact ⟨j, hj⟩
  have hmem' : ∀ j, ∃ i, singularValues T i = singularValues (sqrt T) j ^ 2 := fun j => by
    have : singularValues (sqrt T) j ^ 2 ∈
        Multiset.map (fun i => singularValues (sqrt T) i ^ 2) Finset.univ.val :=
      Multiset.mem_map_of_mem (fun i => singularValues (sqrt T) i ^ 2) (Finset.mem_univ j)
    rw [hms] at this
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp this
    exact ⟨i, hi⟩
  -- ‖T‖ = max s(T)ᵢ and ‖√T‖ = max s(√T)ⱼ (7.88(a))
  apply le_antisymm
  · rw [opNorm_eq_iSup_singularValues (sqrt T)]
    refine Real.iSup_le (fun j => ?_) (Real.sqrt_nonneg _)
    obtain ⟨i, hi⟩ := hmem' j
    rw [Real.le_sqrt (singularValues_nonneg _ j) (opNorm_nonneg T), ← hi]
    exact singularValues_le_opNorm T i
  · have hle : opNorm T ≤ opNorm (sqrt T) ^ 2 := by
      rw [opNorm_eq_iSup_singularValues T]
      refine Real.iSup_le (fun i => ?_) (sq_nonneg _)
      obtain ⟨j, hj⟩ := hmem i
      rw [← hj]
      exact pow_le_pow_left₀ (singularValues_nonneg _ j) (singularValues_le_opNorm _ j) 2
    calc Real.sqrt (opNorm T) ≤ Real.sqrt (opNorm (sqrt T) ^ 2) := Real.sqrt_le_sqrt hle
      _ = opNorm (sqrt T) := Real.sqrt_sq (opNorm_nonneg _)

/-- 7F.13 For positive operators {lit}`S, T`,
{lit}`‖S − T‖ ≤ max{‖S‖, ‖T‖} ≤ ‖S + T‖`. -/
theorem exercise_7F_13 {S T : V →ₗ[𝕜] V} (hS : S.IsPositive) (hT : T.IsPositive) :
    opNorm (S - T) ≤ max (opNorm S) (opNorm T) ∧
      max (opNorm S) (opNorm T) ≤ opNorm (S + T) := by
  -- S - T is self-adjoint, so by 7F.2 ‖S - T‖ = |λ| for an eigenvalue λ; take a unit eigenvector v
  -- λ = ⟪(S - T)v, v⟫ = ⟪Sv, v⟫ - ⟪Tv, v⟫, with 0 ≤ ⟪Sv, v⟫ ≤ ‖S‖ and 0 ≤ ⟪Tv, v⟫ ≤ ‖T‖
  --   (positivity and Cauchy-Schwarz)
  -- so -‖T‖ ≤ λ ≤ ‖S‖, hence |λ| ≤ max(‖S‖, ‖T‖)
  -- for the second inequality
  --
  -- ‖S‖ = max eigenvalue of S (since S is positive), take corresponding unit eigenvector u
  -- ‖S‖ = ⟪Su, u⟫
  -- ≤ ⟪(S + T)u, u⟫ (since ⟪Tv, v⟫ ≥ 0 positive) ≤ ‖S + T‖ (cauchy-schwarz)
  -- similarly for T, thus max(‖S‖, ‖T‖) ≤ ‖S + T‖
  rcases subsingleton_or_nontrivial V with hV | hV
  · -- V = 0: every norm is 0
    have h0 : ∀ A : V →ₗ[𝕜] V, opNorm A = 0 := fun A =>
      opNorm_eq_zero.mpr (LinearMap.ext fun v => Subsingleton.elim _ _)
    simp [h0]
  -- for a unit vector u, re ⟪A u, u⟫ ≤ ‖A u‖ ‖u‖ ≤ ‖A‖ (Cauchy–Schwarz, 7.89)
  have hle : ∀ (A : V →ₗ[𝕜] V) (u : V), ‖u‖ = 1 → RCLike.re ⟪A u, u⟫_𝕜 ≤ opNorm A :=
    fun A u hu => (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
      simpa [hu] using opNorm_apply_le A u
  -- self-adjoint A: by 7F.2, ‖A‖ = |λ| for a (real) eigenvalue λ; for a unit eigenvector u,
  -- ⟪A u, u⟫ = λ
  have key : ∀ A : V →ₗ[𝕜] V, A.IsSymmetric →
      ∃ u : V, ‖u‖ = 1 ∧ ∃ r : ℝ, |r| = opNorm A ∧ RCLike.re ⟪A u, u⟫_𝕜 = r := by
    intro A hA
    obtain ⟨⟨μ, hμ, hμn⟩, -⟩ := exercise_7F_2 A hA
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hreal : ((RCLike.re μ : ℝ) : 𝕜) = μ :=
      RCLike.conj_eq_iff_re.mp (hA.conj_eigenvalue_eq_self hμ)
    have hu := norm_smul_inv_norm (𝕜 := 𝕜) hv.2
    refine ⟨_, hu, RCLike.re μ, ?_, ?_⟩
    · rw [← hμn]
      conv_rhs => rw [← hreal]
      rw [RCLike.norm_ofReal]
    · rw [map_smul, hv.apply_eq_smul, smul_comm, inner_smul_left, inner_self_eq_norm_sq_to_K, hu]
      conv_lhs => rw [← hreal]
      simp
  -- ‖A‖ ≤ ‖A + B‖ for positive A, B: λ = ‖A‖ ≥ 0, so with a unit eigenvector u,
  -- ‖A‖ = ⟪A u, u⟫ ≤ ⟪A u, u⟫ + ⟪B u, u⟫ = ⟪(A + B) u, u⟫ ≤ ‖A + B‖
  have half : ∀ A B : V →ₗ[𝕜] V, A.IsPositive → B.IsPositive → opNorm A ≤ opNorm (A + B) := by
    intro A B hA hB
    obtain ⟨u, hu, r, hr, hre⟩ := key A hA.isSymmetric
    have h1 := hle (A + B) u hu
    rw [LinearMap.add_apply, inner_add_left, map_add, hre] at h1
    rw [← hr, abs_of_nonneg (hre ▸ hA.re_inner_nonneg_left u)]
    linarith [hB.re_inner_nonneg_left u]
  refine ⟨?_, max_le (half S T hS hT) (add_comm T S ▸ half T S hT hS)⟩
  -- λ = ⟪S v, v⟫ - ⟪T v, v⟫ ∈ [-‖T‖, ‖S‖], so |λ| ≤ max(‖S‖, ‖T‖)
  obtain ⟨v, hv, r, hr, hre⟩ := key (S - T) (hS.isSymmetric.sub hT.isSymmetric)
  rw [LinearMap.sub_apply, inner_sub_left, map_sub] at hre
  rw [← hr]
  refine abs_le.mpr ⟨?_, ?_⟩ <;>
    linarith [hle S v hv, hle T v hv, hS.re_inner_nonneg_left v, hT.re_inner_nonneg_left v,
      le_max_left (opNorm S) (opNorm T), le_max_right (opNorm S) (opNorm T)]

/-- 7F.14 If {lit}`‖P_U − P_W‖ < 1`, then {lit}`dim U = dim W`. -/
theorem exercise_7F_14 (U W' : Submodule 𝕜 V)
    (h : opNorm ((U.starProjection : V →ₗ[𝕜] V) - (W'.starProjection : V →ₗ[𝕜] V)) < 1) :
    finrank 𝕜 U = finrank 𝕜 W' := by
  -- if Uᗮ ∩ W is non trivial, we get a contradiction as that
  -- would be a vector s.t. (P_U - P_W)v = v - 0, this contradicts ‖P_U - P_W‖ < 1.
  -- by symmetry U ∩ Wᗮ is also trivial.
  -- will use contradition w.l.o.g assume dim U > dim W.
  -- then dim Wᗮ + dim U > dim V, so U ∩ Wᗮ is non trivial, contradiction.
  -- one direction: if ‖P_A - P_B‖ < 1 then dim A ≤ dim B
  have hdir : ∀ A B : Submodule 𝕜 V,
      opNorm ((A.starProjection : V →ₗ[𝕜] V) - (B.starProjection : V →ₗ[𝕜] V)) < 1 →
      finrank 𝕜 A ≤ finrank 𝕜 B := by
    intro A B hAB
    by_contra hlt
    -- dim A + dim Bᗮ > dim V (6.51), so A ∩ Bᗮ ≠ 0 (2.43)
    have h1 := Submodule.finrank_add_finrank_orthogonal B
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq A Bᗮ
    have h3 := Submodule.finrank_le (A ⊔ Bᗮ)
    obtain ⟨⟨v, hv⟩, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < finrank 𝕜 ↥(A ⊓ Bᗮ) by omega)
    have hv0' : v ≠ 0 := fun h => hv0 (Subtype.ext h)
    -- (P_A - P_B) v = v - 0 = v, contradicting ‖P_A - P_B‖ < 1
    have happ : ((A.starProjection : V →ₗ[𝕜] V) - (B.starProjection : V →ₗ[𝕜] V)) v = v := by
      rw [LinearMap.sub_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
        A.starProjection_eq_self_iff.mpr (Submodule.mem_inf.mp hv).1,
        (B.starProjection_apply_eq_zero_iff).mpr (Submodule.mem_inf.mp hv).2, sub_zero]
    have h4 := opNorm_apply_le ((A.starProjection : V →ₗ[𝕜] V) - (B.starProjection : V →ₗ[𝕜] V)) v
    rw [happ] at h4
    have := mul_lt_mul_of_pos_right hAB (norm_pos_iff.mpr hv0')
    linarith
  -- ‖P_W - P_U‖ = ‖P_U - P_W‖, so both directions apply
  have hsymm : opNorm ((W'.starProjection : V →ₗ[𝕜] V) - (U.starProjection : V →ₗ[𝕜] V)) =
      opNorm ((U.starProjection : V →ₗ[𝕜] V) - (W'.starProjection : V →ₗ[𝕜] V)) := by
    rw [show (W'.starProjection : V →ₗ[𝕜] V) - U.starProjection =
        (-1 : 𝕜) • ((U.starProjection : V →ₗ[𝕜] V) - W'.starProjection) by
      rw [neg_one_smul, neg_sub], opNorm_smul, norm_neg, norm_one, one_mul]
  exact le_antisymm (hdir U W' h) (hdir W' U (hsymm ▸ h))

variable (𝕜) in
/-- The answer to 7F.15. -/
-- T = (0 0 1; 2 0 0; 0 3 0), thus T∗ = (0 2 0; 0 0 3; 1 0 0)
-- T∗ T = (0 0 1; 2 0 0; 0 3 0)∗ (0 0 1; 2 0 0; 0 3 0) = (4 0 0; 0 9 0; 0 0 1)
-- so √T∗T = (2 0 0; 0 3 0; 0 0 1) which is trivialy invertable
-- so S = T(√(T∗T))⁻¹ = (0 0 1; 2 0 0; 0 3 0) (2 0 0; 0 3 0; 0 0 1)⁻¹ = (0 0 1; 1 0 0; 0 1 0)
-- clearly unitary as a permutation matrix.
noncomputable def S_7F_15 : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 3) :=
  Matrix.toEuclideanLin !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- 7F.15 For {lit}`T(z₁,z₂,z₃) = (z₃, 2z₁, 3z₂)` on {lit}`𝔽³`, an explicit unitary
{lit}`S` with {lit}`T = S√(T*T)`. -/
theorem exercise_7F_15 (T : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 3))
    (hT : ∀ z : EuclideanSpace 𝕜 (Fin 3), T z = !₂[z 2, 2 * z 0, 3 * z 1]) :
    S_7F_15 𝕜 ∈ unitary (EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 3)) ∧
      T = S_7F_15 𝕜 ∘ₗ sqrt (T∗ ∘ₗ T) := by
  have hS : ∀ z : EuclideanSpace 𝕜 (Fin 3), S_7F_15 𝕜 z = !₂[z 2, z 0, z 1] := by
    intro z; ext i
    fin_cases i <;> simp [S_7F_15, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  have hTA : T = Matrix.toEuclideanLin !![0, 0, 1; 2, 0, 0; 0, 3, 0] := by
    ext z i
    fin_cases i <;> simp [hT, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  -- R = diag(2, 3, 1) is positive with R² = T∗T = diag(4, 9, 1), so R = √(T∗T) (7.39)
  set R : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 3) :=
    Matrix.toEuclideanLin (Matrix.diagonal ![2, 3, 1])
  have hRz : ∀ z : EuclideanSpace 𝕜 (Fin 3), R z = !₂[2 * z 0, 3 * z 1, z 2] := by
    intro z; ext i
    fin_cases i <;> simp [R, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hRpos : R.IsPositive := by
    refine ((tfae_isPositive R).out 3 1).mp (show HasNonnegDiagonalMatrix R from
      ⟨_, EuclideanSpace.basisFun (Fin 3) 𝕜, ![2, 3, 1], fun i => by fin_cases i <;> norm_num,
        toMatrixOrthonormal_eq_diagonal _ fun i => ?_⟩)
    ext j
    fin_cases i <;> fin_cases j <;> simp [hRz, RCLike.real_smul_eq_coe_mul] <;> norm_cast
  have hRR : R ∘ₗ R = T∗ ∘ₗ T := by
    rw [hTA, adjComp_toEuclideanLin]
    ext z i
    fin_cases i <;> norm_num [hRz, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.mul_apply, map_ofNat]
  rw [← eq_sqrt (adjoint_comp_self_isPositive T) hRpos hRR]
  refine ⟨(mem_unitary_iff_isometry _).mpr ((isometry_iff_norm _).mpr fun z => ?_), ?_⟩
  · -- S permutes the coordinates, so it preserves norms
    rw [hS, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp
    ring_nf
  · -- T = S R: S (2z₁, 3z₂, z₃) = (z₃, 2z₁, 3z₂)
    ext z i
    fin_cases i <;> simp [hT, hS, hRz]

/-- 7F.16 If {lit}`S` is positive invertible, there is {lit}`δ > 0` such that every
self-adjoint {lit}`T` with {lit}`‖S − T‖ < δ` is positive. -/
theorem exercise_7F_16 (S : V →ₗ[𝕜] V) (hS : S.IsPositive) (hSinv : Function.Bijective S) :
    ∃ δ > 0, ∀ T : V →ₗ[𝕜] V, LinearMap.IsSymmetric T → opNorm (S - T) < δ →
      T.IsPositive := by
  -- roughly take δ equal to the smallest eigenvalue/singular value of S, which is > 0 (by invertability).
  -- then ‖S − T‖ < δ ensures that T's eigenvalues cannot be too far from those of S,
  -- hence remain positive.
  -- ⟪T v,v⟫ = ⟪S v,v⟫ + ⟪(T - S) v,v⟫ ≥ λ_min(S)‖v‖² - ‖T - S‖‖v‖² ≥ (λ_min(S) - δ)‖v‖² = 0
  -- where ⟪Sv,v⟫ ≥ λ_min(S)‖v‖² by using spectral theorem to find
  -- an orthonormal eigenbasis of S ei, then ⟪Sv,v⟫ = ∑ i λ_i |⟪v,e_i⟫|² ≥ λ_min(S)‖v‖².
  -- and |⟪(T-S)v,v⟫| ≤ ‖(T-S)v‖‖v‖ ≤ ‖T-S‖‖v‖².
  -- so ⟪(T-S)v,v⟫ ≥ - ‖T-S‖‖v‖² = - ‖S-T‖‖v‖² ≥ - δ‖v‖².
  rcases subsingleton_or_nontrivial V with hV | hV
  · -- V = 0: every self-adjoint operator is positive
    exact ⟨1, one_pos, fun T hT _ => ⟨hT, fun v => by rw [Subsingleton.elim v 0]; simp⟩⟩
  -- orthonormal eigenbasis S eᵢ = λᵢ eᵢ (spectral theorem), λ_min = λ_{i₀}
  obtain ⟨n, e, μ, he⟩ := LADR.Section_7B.exists_orthonormalBasis_eigenvectors S hS.isSymmetric
  have := e.toBasis.index_nonempty
  obtain ⟨i₀, -, hmin⟩ := Finset.univ.exists_min_image μ Finset.univ_nonempty
  -- λ_min > 0: λ_min ≥ 0 since S is positive, and λ_min ≠ 0 since S is injective
  have hm0 : 0 < μ i₀ := by
    have hnn : 0 ≤ μ i₀ := RCLike.ofReal_nonneg.mp (LADR.Section_7C.eigenvalue_nonneg hS
      (Module.End.hasEigenvalue_of_hasEigenvector
        (LADR.Section_7B.hasEigenvector_of_orthonormalBasis e (he i₀))))
    refine hnn.lt_of_ne fun h => e.orthonormal.ne_zero i₀ (hSinv.1 ?_)
    rw [he, ← h, RCLike.ofReal_zero, zero_smul, map_zero]
  -- ⟪S v, v⟫ = ∑ λᵢ |⟪v, eᵢ⟫|² ≥ λ_min ‖v‖²
  have hSv : ∀ v, RCLike.re ⟪S v, v⟫_𝕜 = ∑ i, μ i * ‖⟪e i, v⟫_𝕜‖ ^ 2 := by
    intro v
    rw [← e.sum_inner_mul_inner (S v) v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hS.isSymmetric, he, inner_smul_right, ← inner_conj_symm v (e i), mul_assoc,
      RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  have hlow : ∀ v, μ i₀ * ‖v‖ ^ 2 ≤ RCLike.re ⟪S v, v⟫_𝕜 := by
    intro v
    rw [hSv, LADR.Section_6B.parseval e v, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hmin i (Finset.mem_univ _)) (sq_nonneg _)
  -- δ = λ_min
  refine ⟨μ i₀, hm0, fun T hT hST => ⟨hT, fun v => ?_⟩⟩
  -- re ⟪(S - T) v, v⟫ ≤ ‖(S - T) v‖ ‖v‖ ≤ ‖S - T‖ ‖v‖² < δ ‖v‖²
  have h1 : RCLike.re ⟪(S - T) v, v⟫_𝕜 ≤ opNorm (S - T) * ‖v‖ ^ 2 :=
    (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (opNorm_apply_le _ v) (norm_nonneg v)
  have h2 : RCLike.re ⟪T v, v⟫_𝕜 = RCLike.re ⟪S v, v⟫_𝕜 - RCLike.re ⟪(S - T) v, v⟫_𝕜 := by
    rw [LinearMap.sub_apply, inner_sub_left, map_sub]
    ring
  have h3 := mul_le_mul_of_nonneg_right hST.le (sq_nonneg ‖v‖)
  linarith [hlow v]

/-- 7F.17 The functional {lit}`φ_u(v) = ⟨v, u⟩` has {lit}`‖φ_u‖ = ‖u‖`. -/
theorem exercise_7F_17 (u : V) : opNorm (innerₛₗ 𝕜 u) = ‖u‖ := by
  -- |φ_u(v)| = |⟪v, u⟫| ≤ ‖v‖ ‖u‖, by cauchy-schwarz inequality.
  -- Hence opNorm (innerₛₗ 𝕜 u) ≤ ‖u‖.
  -- To see equality, take v = u, then φ_u(u) = ‖u‖²
  apply le_antisymm
  · refine (opNorm_le_iff (norm_nonneg u)).mpr fun v => ?_
    rw [innerₛₗ_apply_apply]
    exact norm_inner_le_norm u v
  · -- u = 0 is trivial; otherwise ‖u‖² = |φ_u(u)| ≤ ‖φ_u‖ ‖u‖ (7.89), divide by ‖u‖
    rcases eq_or_ne u 0 with rfl | hu
    · rw [norm_zero]; exact opNorm_nonneg _
    have h := opNorm_apply_le (innerₛₗ 𝕜 u) u
    rw [innerₛₗ_apply_apply, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm,
      sq] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hu)

/-- 7F.18(a) For an orthonormal basis {lit}`e`,
{lit}`max ‖Teₖ‖ ≤ ‖T‖ ≤ (∑ ‖Teₖ‖²)^(1/2)`. -/
theorem exercise_7F_18a (T : V →ₗ[𝕜] W) (e : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V) :
    (⨆ k, ‖T (e k)‖) ≤ opNorm T ∧ opNorm T ≤ Real.sqrt (∑ k, ‖T (e k)‖ ^ 2) := by
  -- first inequality, trivial application of defitinion of opnorm, ‖T (e i)‖ = ‖T (e i)‖/‖e i‖ ≤ opNorm T
  -- second inequality, we have proved ∑k, ‖T (e k)‖² = ∑ k, sₖ² for all singular values.
  --   since ‖T‖² = s₁², the inequality is trivial.
  refine ⟨Real.iSup_le (fun k => ?_) (opNorm_nonneg T), ?_⟩
  · simpa [e.orthonormal.1 k] using opNorm_apply_le T (e k)
  · rw [exercise_7E_11a T e, opNorm_eq_iSup_singularValues]
    refine Real.iSup_le (fun i => Real.le_sqrt_of_sq_le ?_) (Real.sqrt_nonneg _)
    exact Finset.single_le_sum (f := fun i => singularValues T i ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- 7F.18(b) {lit}`‖T‖ = (∑ ‖Teₖ‖²)^(1/2)` iff {lit}`dim range T ≤ 1`. -/
theorem exercise_7F_18b (T : V →ₗ[𝕜] W) (e : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V) :
    opNorm T = Real.sqrt (∑ k, ‖T (e k)‖ ^ 2) ↔ finrank 𝕜 (LinearMap.range T) ≤ 1 := by
  -- following a), s₂, s₃, … must all be zero for equality to hold
  -- so Tv = s₁ ⟨v, e₁⟩ f₁, which means range of T is at most 1-dimensional.
  -- conversely, if dim range T ≤ 1, s₂, s₃, … have to be zero, so equality holds.
  rw [exercise_7E_11a T e]
  have hrank := LinearMap.finrank_range_le T
  rcases Nat.eq_zero_or_pos (finrank 𝕜 V) with h0 | h0
  · -- V = 0: both sides hold
    have : IsEmpty (Fin (finrank 𝕜 V)) := by rw [h0]; infer_instance
    refine iff_of_true ?_ (by omega)
    rw [opNorm_eq_iSup_singularValues, Real.iSup_of_isEmpty, Finset.univ_eq_empty,
      Finset.sum_empty, Real.sqrt_zero]
  -- ‖T‖ = s₁ (7.88(a)), the singular values being in decreasing order
  let i₁ : Fin (finrank 𝕜 V) := ⟨0, h0⟩
  have hT : opNorm T = singularValues T i₁ := by
    refine le_antisymm ?_ (singularValues_le_opNorm T i₁)
    rw [opNorm_eq_iSup_singularValues]
    exact Real.iSup_le (fun i => singularValues_antitone T (Fin.le_def.mpr (Nat.zero_le _)))
      (singularValues_nonneg T i₁)
  constructor
  · -- if dim range T ≥ 2 then s₂ ≠ 0, but s₁² + s₂² ≤ ∑ sⱼ² = s₁²
    intro h
    by_contra! hr
    let i₂ : Fin (finrank 𝕜 V) := ⟨1, by omega⟩
    have hs₂ : singularValues T i₂ ≠ 0 := (singularValues_ne_zero_iff T i₂).mpr hr
    have hne : i₁ ≠ i₂ := by simp [i₁, i₂]
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i₁, i₂})
      (fun i _ _ => sq_nonneg (singularValues T i))
    rw [Finset.sum_pair hne, ← Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), ← h,
      hT] at hsum
    linarith [pow_pos ((singularValues_nonneg T i₂).lt_of_ne' hs₂) 2]
  · -- if dim range T ≤ 1 then sⱼ = 0 for j ≥ 2, so ∑ sⱼ² = s₁²
    intro hr
    rw [Finset.sum_eq_single i₁ (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h),
      Real.sqrt_sq (singularValues_nonneg T i₁), hT]
    have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have hsi : singularValues T i = 0 := by
      by_contra hs
      have := (singularValues_ne_zero_iff T i).mp hs
      omega
    rw [hsi, zero_pow two_ne_zero]

/-- 7F.19 The C-star identity {lit}`‖T* T‖ = ‖T‖²`, the starting point for the
theory of C-star-algebras. -/
@[avoiding ContinuousLinearMap.norm_adjoint_comp_self]
theorem exercise_7F_19 (T : V →ₗ[𝕜] W) :
    opNorm (T∗ ∘ₗ T) = opNorm T ^ 2 := by
  -- using SVD
  -- T∗ T = ∑k s_k² ⟪·, e_k⟫ e_k as shown
  -- thus ‖T∗ T‖ = max s_k² = (max s_k)² = ‖T‖²
  have hs := singularValues_eq_of_orthonormalBasis (T := T∗ ∘ₗ T)
    (fun i => sq_nonneg (singularValues T i))
    (fun _ j hij => pow_le_pow_left₀ (singularValues_nonneg T j) (singularValues_antitone T hij) 2)
    (svdBasis T) (svdBasis T).orthonormal (adjComp_apply_svdBasis T)
  rw [opNorm_eq_iSup_singularValues, hs, opNorm_eq_iSup_singularValues,
    Real.iSup_pow_of_ne_zero (singularValues_nonneg T) two_ne_zero]

/-- For a normal operator {lit}`T`, the singular values of {lit}`Tᵏ` are the {lit}`k`-th powers
of those of {lit}`T`: {lit}`(Tᵏ)* Tᵏ = (T* T)ᵏ`, which maps {lit}`eᵢ` to {lit}`(sᵢᵏ)² eᵢ`. -/
theorem singularValues_pow {T : V →ₗ[𝕜] V} (hT : IsStarNormal T) (k : ℕ) :
    singularValues (T ^ k) = fun i => singularValues T i ^ k := by
  have hcomm : (T ^ k)∗ ∘ₗ (T ^ k) = (T∗ ∘ₗ T) ^ k := by
    have h : star (T ^ k) * T ^ k = (star T * T) ^ k := by
      rw [star_pow, (show Commute (star T) T from hT.star_comm_self).mul_pow]
    exact h
  have hpow : ∀ (m : ℕ) (i : Fin (finrank 𝕜 V)), ((T∗ ∘ₗ T) ^ m) (svdBasis T i)
      = (((singularValues T i ^ 2) ^ m : ℝ) : 𝕜) • svdBasis T i := by
    intro m i
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Module.End.mul_apply, adjComp_apply_svdBasis, map_smul, ih, smul_smul,
        ← RCLike.ofReal_mul, ← pow_succ']
  have hanti : Antitone fun i => (singularValues T i ^ k) ^ 2 := fun _ j hij =>
    pow_le_pow_left₀ (pow_nonneg (singularValues_nonneg T j) k)
      (pow_le_pow_left₀ (singularValues_nonneg T j) (singularValues_antitone T hij) k) 2
  have h := ofFn_singularValues_of_orthonormalBasis (T ^ k) (svdBasis T) _ hanti
    fun i => by rw [hcomm, hpow, pow_right_comm]
  simp only [Real.sqrt_sq (pow_nonneg (singularValues_nonneg T _) k)] at h
  exact List.ofFn_injective h

/-- 7F.20 For a normal operator {lit}`T` and {lit}`k ≥ 1`, {lit}`‖Tᵏ‖ = ‖T‖ᵏ`. -/
theorem exercise_7F_20 {T : V →ₗ[𝕜] V} (hT : IsStarNormal T) (k : ℕ) (hk : 0 < k) :
    opNorm (T ^ k) = opNorm T ^ k := by
  -- ‖T^k‖ = max singular value of T^k = max sqroot ofeigenvalue of T∗ᵏTᵏ
  -- but T∗ᵏTᵏ = (T∗T)ᵏ because T is normal
  -- and eigenvalues of (T∗T)ᵏ are the k-th powers of the eigenvalues of T∗T
  -- which are squares of the singular values of T raised to the k-th power
  -- thus ‖T^k‖ = max singular value of T^k = (max singular value of T)^k = ‖T‖^k
  rw [opNorm_eq_iSup_singularValues, singularValues_pow hT, opNorm_eq_iSup_singularValues,
    Real.iSup_pow_of_ne_zero (singularValues_nonneg T) hk.ne']

/-- 7F.21 If {lit}`dim V, dim W > 1`, the operator norm on {lit}`ℒ(V, W)` does not
come from an inner product. -/
theorem exercise_7F_21 (hV : 1 < finrank 𝕜 V) (hW : 1 < finrank 𝕜 W) :
    ¬ ∃ g : (V →ₗ[𝕜] W) → (V →ₗ[𝕜] W) → 𝕜, Section_6A.IsInnerProductForm g ∧
      ∀ T : V →ₗ[𝕜] W, opNorm T = Real.sqrt (RCLike.re (g T T)) := by
  -- consider a 2x2 subspace, where we still have the operator norm induced by the inner product.
  -- now ‖I00 + I11‖ = I = 1, and ‖I00 - I11‖ = max singular value = 1
  -- if inner-product induced norms, we have parallelogram equality
  -- 2 = ‖I00 + I11‖² + ‖I00 - I11‖² = 2(‖I00‖² + ‖I11‖²) = 4
  -- contradiction
  rintro ⟨g, ⟨hadd, -, hsymm, hpos, -⟩, hg⟩
  -- orthonormal e₀, e₁ in V and f₀, f₁ in W
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → V, Orthonormal 𝕜 e :=
    ⟨_, (stdOrthonormalBasis 𝕜 V).orthonormal.comp _ (Fin.castLE_injective hV)⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin 2 → W, Orthonormal 𝕜 f :=
    ⟨_, (stdOrthonormalBasis 𝕜 W).orthonormal.comp _ (Fin.castLE_injective hW)⟩
  -- A c = c₀ I00 + c₁ I11, i.e. A c v = c₀ ⟨v, e₀⟩ f₀ + c₁ ⟨v, e₁⟩ f₁
  let A : (Fin 2 → 𝕜) → V →ₗ[𝕜] W := fun c =>
    ∑ k, c k • (innerₛₗ 𝕜 (e k)).smulRight (f k)
  have hAv : ∀ c v, A c v = ∑ k, (c k * ⟪e k, v⟫_𝕜) • f k := fun c v => by
    simp [A, smul_smul]
  -- ‖A c‖ = 1 when |c₀|, |c₁| ≤ 1 and one of them is 1
  have hA : ∀ c : Fin 2 → 𝕜, (∀ k, ‖c k‖ ≤ 1) → ∀ j, ‖c j‖ = 1 → opNorm (A c) = 1 := by
    intro c hc j hj
    apply le_antisymm
    · refine (opNorm_le_iff zero_le_one).mpr fun v => ?_
      rw [one_mul, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, hAv,
        norm_sum_smul_sq hf]
      refine (Finset.sum_le_sum fun k _ => ?_).trans (he.sum_inner_products_le v)
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hc k)) 2
    · have hj' : A c (e j) = c j • f j := by
        simp [hAv, orthonormal_iff_ite.mp he]
      have h := opNorm_apply_le (A c) (e j)
      rwa [hj', norm_smul, hj, hf.1, he.1, mul_one, mul_one] at h
  have h00 : opNorm (A ![1, 0]) = 1 := hA _ (by simp [Fin.forall_fin_two]) 0 (by simp)
  have h11 : opNorm (A ![0, 1]) = 1 := hA _ (by simp [Fin.forall_fin_two]) 1 (by simp)
  have hp : opNorm (A ![1, 0] + A ![0, 1]) = 1 := by
    rw [show A ![1, 0] + A ![0, 1] = A ![1, 1] by simp [A, Fin.sum_univ_two]]
    exact hA _ (by simp [Fin.forall_fin_two]) 0 (by simp)
  have hm : opNorm (A ![1, 0] - A ![0, 1]) = 1 := by
    rw [show A ![1, 0] - A ![0, 1] = A ![1, -1] by simp [A, Fin.sum_univ_two, sub_eq_add_neg]]
    exact hA _ (by simp [Fin.forall_fin_two]) 0 (by simp)
  -- parallelogram equality for the norm induced by g
  have hsq : ∀ T, opNorm T ^ 2 = RCLike.re (g T T) := fun T => by
    rw [hg, Real.sq_sqrt (RCLike.nonneg_iff.mp (hpos T)).1]
  have hre : ∀ S T, RCLike.re (g S T) = RCLike.re (g T S) := fun S T => by
    rw [hsymm S T, RCLike.conj_re]
  have hadd' : ∀ S T R, RCLike.re (g (S + T) R) = RCLike.re (g S R) + RCLike.re (g T R) :=
    fun S T R => by rw [hadd, map_add]
  have hsub' : ∀ S T R, RCLike.re (g (S - T) R) = RCLike.re (g S R) - RCLike.re (g T R) :=
    fun S T R => by rw [eq_sub_iff_add_eq, ← hadd', sub_add_cancel]
  have hpar : ∀ S T, opNorm (S + T) ^ 2 + opNorm (S - T) ^ 2
      = 2 * (opNorm S ^ 2 + opNorm T ^ 2) := fun S T => by
    rw [hsq, hsq, hsq, hsq, hadd', hsub', hre S (S + T), hre T (S + T), hre S (S - T),
      hre T (S - T), hadd', hadd', hsub', hsub']
    ring
  have h := hpar (A ![1, 0]) (A ![0, 1])
  rw [hp, hm, h00, h11] at h
  norm_num at h

/-- 7F.22 With {lit}`s₁ ≥ ⋯ ≥ sₙ` the singular values of {lit}`T` and {lit}`1 ≤ k ≤ n`,
{lit}`min{‖T|U‖ : dim U = k} = s_{n−k+1}` (0-indexed: entry {lit}`n − k`). -/
theorem exercise_7F_22 (T : V →ₗ[𝕜] W) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ finrank 𝕜 V) :
    IsLeast {r : ℝ | ∃ U : Submodule 𝕜 V, finrank 𝕜 U = k ∧ opNorm (T ∘ₗ U.subtype) = r}
      (singularValues T ⟨finrank 𝕜 V - k, by omega⟩) := by
  -- take U of dim k, the intersection with span{e₁, …, e_{n−k+1}}, corresponding to the biggest
  -- n-k+1 singular values, is non-trivial by dimension argument (k + (n-k+1) > n), so there is
  -- u ≠ 0 in U that equals u = ∑i=1 to n-k+1 of ⟨u, ei⟩ ei, thus
  -- ‖T|U u‖ = ‖T u‖ ≥ s_{n−k+1} ‖u‖, thus min{‖T|U‖ : dim U = k} ≥ s_{n−k+1}
  -- to show equality, take U span of the ei corresponding to the smallest k singular values
  -- then ‖T|U‖ = s_{n−k+1}, achieving the minimum.
  set s := singularValues T ⟨finrank 𝕜 V - k, by omega⟩
  have hs0 : 0 ≤ s := singularValues_nonneg T _
  let e := svdBasis T
  -- the span of m of the eᵢ has dimension m, and its vectors are orthogonal to the other eᵢ
  have hdim : ∀ {m : ℕ} (φ : Fin m → Fin (finrank 𝕜 V)), Function.Injective φ →
      finrank 𝕜 (Submodule.span 𝕜 (Set.range (e ∘ φ))) = m := fun φ hφ => by
    rw [finrank_span_eq_card (e.orthonormal.comp φ hφ).linearIndependent, Fintype.card_fin]
  have hperp : ∀ {m : ℕ} (φ : Fin m → Fin (finrank 𝕜 V)) (i), (∀ j, φ j ≠ i) →
      ∀ v ∈ Submodule.span 𝕜 (Set.range (e ∘ φ)), ⟪e i, v⟫_𝕜 = 0 := fun φ i hi v hv => by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact e.orthonormal.2 (hi j).symm
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  -- dim U = k implies s ≤ ‖T|U‖
  have hlower : ∀ U : Submodule 𝕜 V, finrank 𝕜 U = k → s ≤ opNorm (T ∘ₗ U.subtype) := by
    intro U hU
    let φ : Fin (finrank 𝕜 V - k + 1) → Fin (finrank 𝕜 V) := fun j => ⟨j, by omega⟩
    have hE := hdim φ fun i j h => Fin.ext (Fin.mk.inj h)
    set E := Submodule.span 𝕜 (Set.range (e ∘ φ))
    have hne : U ⊓ E ≠ ⊥ := fun h => by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq U E
      have h2 := Submodule.finrank_le (U ⊔ E)
      rw [h, finrank_bot] at h1
      omega
    obtain ⟨u, ⟨huU, huE⟩, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hTu : s * ‖u‖ ≤ ‖T u‖ := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero, mul_pow,
        norm_apply_sq_eq_sum, ← e.sum_sq_norm_inner_right u, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : (i : ℕ) ≤ finrank 𝕜 V - k
      · have : s ≤ singularValues T i := singularValues_antitone T (Fin.le_def.mpr hi)
        gcongr
      · have h0 : ⟪e i, u⟫_𝕜 = 0 := hperp φ i (fun j h => hi (by
          have := congrArg Fin.val h
          simp only [φ] at this
          omega)) u huE
        rw [h0]
        simp
    exact le_of_mul_le_mul_right (hTu.trans (opNorm_apply_le (T ∘ₗ U.subtype) ⟨u, huU⟩))
      (norm_pos_iff.mpr hu0)
  refine ⟨?_, fun r ⟨U, hU, hr⟩ => hr ▸ hlower U hU⟩
  -- equality for U = span{e_{n−k+1}, …, eₙ}
  let φ : Fin k → Fin (finrank 𝕜 V) := fun j => ⟨finrank 𝕜 V - k + j, by omega⟩
  have hU := hdim φ fun i j h => Fin.ext (by have := Fin.mk.inj h; omega)
  refine ⟨_, hU, le_antisymm ((opNorm_le_iff hs0).mpr fun ⟨u, hu⟩ => ?_) (hlower _ hU)⟩
  change ‖T u‖ ≤ s * ‖u‖
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
    norm_apply_sq_eq_sum, ← e.sum_sq_norm_inner_right u, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : finrank 𝕜 V - k ≤ (i : ℕ)
  · have h1 : singularValues T i ≤ s := singularValues_antitone T (Fin.le_def.mpr hi)
    have h2 := singularValues_nonneg T i
    gcongr
  · have h0 : ⟪e i, u⟫_𝕜 = 0 := hperp φ i (fun j h => hi (by
      have := congrArg Fin.val h
      simp only [φ] at this
      omega)) u hu
    rw [h0]
    simp

/-- 7F.23 Every {lit}`T ∈ ℒ(V, W)` is uniformly continuous. -/
theorem exercise_7F_23 (T : V →ₗ[𝕜] W) : UniformContinuous T := by
  -- For every ε > 0, we need to find δ > 0 such that any v,w ∈ V with ‖v - w‖ < δ,
  -- implies ‖T v - T w‖ < ε.
  -- but ‖T v - T w‖ = ‖T (v - w)‖ ≤ ‖T‖ * ‖v - w‖, so we can take δ = ε / (‖T‖ + 1) (to avoid T = 0 case).
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  have hT : 0 < opNorm T + 1 := by linarith [opNorm_nonneg T]
  refine ⟨ε / (opNorm T + 1), div_pos hε hT, fun {v w} hvw => ?_⟩
  rw [dist_eq_norm] at hvw ⊢
  calc ‖T v - T w‖ = ‖T (v - w)‖ := by rw [map_sub]
    _ ≤ opNorm T * ‖v - w‖ := opNorm_apply_le T _
    _ ≤ (opNorm T + 1) * ‖v - w‖ := by gcongr; linarith
    _ < ε := by rwa [mul_comm, ← lt_div_iff₀ hT]

/-- 7F.24 For invertible {lit}`T`, {lit}`‖T⁻¹‖ = ‖T‖⁻¹` iff {lit}`T/‖T‖` is
unitary. -/
theorem exercise_7F_24 (T : V ≃ₗ[𝕜] V) :
    opNorm (T.symm : V →ₗ[𝕜] V) = (opNorm (T : V →ₗ[𝕜] V))⁻¹ ↔
      ((opNorm (T : V →ₗ[𝕜] V))⁻¹ : 𝕜) • (T : V →ₗ[𝕜] V) ∈ unitary (V →ₗ[𝕜] V) := by
  -- for an invertable operator T, T† = T⁻¹ and we have shown
  -- SVD for T†, which has 1/si as singular values,
  -- since ‖T‖ = max singular value, ‖T⁻¹‖ = 1 / min singular value = 1 / sn
  -- and ‖T‖⁻¹ = 1 / max singular value = 1 / s₁
  -- so the condition of ‖T⁻¹‖ = ‖T‖⁻¹ is equivalent to
  -- the largest and smallest (and hence all) singular values being equal.
  -- => if all singular values of T are equal, then the singular values of
  --    T / ‖T‖ are all 1, hence T / ‖T‖ = USVᵗ with
  --    S = I and U,V unitary, hence T / ‖T‖ is unitary as product of two unitary
  -- <= if s_i are singular values of T, then singular values of T / ‖T‖ are
  --    s_i / s_1, thus ≤ 1. But unitary operators have all singular values equal to 1
  --    so s_i = s_1, i.e., all singular values of T / ‖T‖ are equal to 1,
  --    thus singular values of T are all equal.
  -- (if V = {0} there is no s₁ or sₙ, but both sides are trivially true)
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine iff_of_true ?_ (by rw [Subsingleton.elim (_ • _) (1 : V →ₗ[𝕜] V)]; exact one_mem _)
    rw [opNorm_eq_zero.mpr (Subsingleton.elim _ 0), opNorm_eq_zero.mpr (Subsingleton.elim _ 0),
      inv_zero]
  have hn : 0 < finrank 𝕜 V := Module.finrank_pos
  have : Nonempty (Fin (finrank 𝕜 V)) := ⟨⟨0, hn⟩⟩
  set s := singularValues (T : V →ₗ[𝕜] V)
  have hanti : Antitone s := singularValues_antitone _
  have hne : ∀ i, s i ≠ 0 := (injective_iff_singularValues_ne_zero _).mp T.injective
  have hpos : ∀ i, 0 < s i := fun i => (singularValues_nonneg _ i).lt_of_ne' (hne i)
  let first : Fin (finrank 𝕜 V) := ⟨0, hn⟩
  let last : Fin (finrank 𝕜 V) := ⟨finrank 𝕜 V - 1, by omega⟩
  have hfirst : ∀ i, s i ≤ s first := fun i => hanti (Fin.le_def.mpr (Nat.zero_le _))
  have hlast : ∀ i, s last ≤ s i := fun i => hanti (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2))
  -- ‖T‖ = s₁
  have hT : opNorm (T : V →ₗ[𝕜] V) = s first :=
    le_antisymm ((opNorm_eq_iSup_singularValues _).trans_le (ciSup_le hfirst))
      (singularValues_le_opNorm _ _)
  -- ‖T⁻¹‖ = 1 / sₙ, since T⁻¹ has singular values 1 / sᵢ (7E.10)
  have hTinv : opNorm (T.symm : V →ₗ[𝕜] V) = (s last)⁻¹ := by
    have h := exercise_7E_10 T
    apply le_antisymm
    · refine (opNorm_eq_iSup_singularValues _).trans_le (ciSup_le fun j => ?_)
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp
        (h ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j))
      rw [← hi]
      exact inv_anti₀ (hpos _) (hlast i)
    · obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp
        (h.symm ▸ Multiset.mem_map_of_mem (fun i => (s i)⁻¹) (Finset.mem_univ_val last))
      rw [← hj]
      exact singularValues_le_opNorm _ j
  -- T / ‖T‖ has singular values sᵢ / s₁
  have hsmul : singularValues (((s first : 𝕜))⁻¹ • (T : V →ₗ[𝕜] V))
      = fun i => (s first)⁻¹ * s i := by
    have h0 : 0 ≤ (s first)⁻¹ := inv_nonneg.mpr (hpos _).le
    refine singularValues_eq_of_orthonormalBasis (fun i => mul_nonneg h0 (hpos i).le)
      (fun i j hij => mul_le_mul_of_nonneg_left (hanti hij) h0) (svdBasis (T : V →ₗ[𝕜] V))
      ((svdImage_orthonormal (T : V →ₗ[𝕜] V)).comp (fun i => ⟨i, hne i⟩)
        fun i j h => Subtype.mk.inj h) fun i => ?_
    rw [LinearMap.smul_apply, svdBasis_image_eq, smul_smul, RCLike.ofReal_mul, RCLike.ofReal_inv]
    rfl
  -- an operator is unitary iff all its singular values are 1 (7.69)
  rw [hTinv, hT, inv_inj, LADR.Section_7D.mem_unitary_iff_isometry,
    isometry_iff_singularValues_eq_one, hsmul]
  constructor
  · intro h i
    exact (inv_mul_eq_one₀ (hne _)).mpr (le_antisymm (h ▸ hlast i) (hfirst i))
  · intro h
    exact ((inv_mul_eq_one₀ (hne _)).mp (h last)).symm

/-- From the proof of 7.93: if {lit}`T v = s₁⟨v, e₁⟩f₁ + ⋯ + sₘ⟨v, eₘ⟩fₘ` with
{lit}`sₖ ≥ 0` and orthonormal {lit}`eₖ`, {lit}`fₖ`, then
{lit}`√(T*T) v = s₁⟨v, e₁⟩e₁ + ⋯ + sₘ⟨v, eₘ⟩eₘ`. -/
theorem sqrt_adjoint_comp_self_apply_of_sum {ι : Type*} [Fintype ι] {T : V →ₗ[𝕜] W}
    {s : ι → ℝ} {e : ι → V} {f : ι → W} (hs : ∀ k, 0 ≤ s k) (he : Orthonormal 𝕜 e)
    (hf : Orthonormal 𝕜 f) (hT : ∀ v, T v = ∑ k, (s k : 𝕜) • ⟪e k, v⟫_𝕜 • f k) (v : V) :
    sqrt (T∗ ∘ₗ T) v = ∑ k, (s k : 𝕜) • ⟪e k, v⟫_𝕜 • e k := by
  let R : V →ₗ[𝕜] V := ∑ k, (s k : 𝕜) • (innerₛₗ 𝕜 (e k)).smulRight (e k)
  have hR : ∀ v, R v = ∑ k, (s k : 𝕜) • ⟪e k, v⟫_𝕜 • e k := fun v => by simp [R]
  -- T* w = s₁⟨w, f₁⟩e₁ + ⋯ + sₘ⟨w, fₘ⟩eₘ (7.77)
  have hadj : ∀ w, T∗ w = ∑ k, (s k : 𝕜) • ⟪f k, w⟫_𝕜 • e k := fun w => by
    refine ext_inner_left 𝕜 fun v => ?_
    rw [LinearMap.adjoint_inner_right, inner_sum, hT v, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      RCLike.conj_ofReal, inner_conj_symm]
    ring
  -- R is positive
  have hpos : R.IsPositive := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [hR, hR, sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, inner_conj_symm]
      ring
    · rw [hR, sum_inner, map_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      rw [inner_smul_left, inner_smul_left, RCLike.conj_ofReal, RCLike.conj_mul,
        ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
      exact mul_nonneg (hs k) (sq_nonneg _)
  -- and R² = T*T
  have hRR : R ∘ₗ R = T∗ ∘ₗ T := LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hR (R v), hadj]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ⟪e k, R v⟫_𝕜 = s k * ⟪e k, v⟫_𝕜 := by
      simp only [hR, smul_smul]
      exact he.inner_right_fintype _ k
    have h2 : ⟪f k, T v⟫_𝕜 = s k * ⟪e k, v⟫_𝕜 := by
      simp only [hT, smul_smul]
      exact hf.inner_right_fintype _ k
    rw [h1, h2]
  rw [← eq_sqrt (adjoint_comp_self_isPositive T) hpos hRR, hR]

/-- The same formula for an SVD of {lit}`T`. -/
theorem sqrt_adjoint_comp_self_apply_of_isSVD {ι : Type*} [Fintype ι] {T : V →ₗ[𝕜] W} {s : ι → ℝ}
    {e : ι → V} {f : ι → W} (h : IsSVD T s e f) (v : V) :
    sqrt (T∗ ∘ₗ T) v = ∑ k, (s k : 𝕜) • ⟪e k, v⟫_𝕜 • e k :=
  sqrt_adjoint_comp_self_apply_of_sum (fun k => (h.pos k).le) h.orthonormal_left
    h.orthonormal_right h.apply_eq v

/-- 7F.25 For {lit}`T v = ⟨v, u⟩ x` with {lit}`u ≠ 0`,
{lit}`√(T*T) v = (‖x‖/‖u‖) ⟨v, u⟩ u`. -/
theorem exercise_7F_25 (u x : V) (hu : u ≠ 0) (T : V →ₗ[𝕜] V)
    (hT : ∀ v, T v = ⟪u, v⟫_𝕜 • x) (v : V) :
    sqrt (T∗ ∘ₗ T) v = (((‖x‖ / ‖u‖ : ℝ) : 𝕜) * ⟪u, v⟫_𝕜) • u := by
  -- normalize u and x (if x = 0, both sides are 0), to get a single rank SVD
  -- Tv = ⟪v, u/‖u‖⟫ ‖u‖ (x/‖x‖) * ‖x‖
  -- so s1 = ‖x‖‖u‖
  -- then we have shown that sqrt T* T
  -- = s1 ⟪v, u/‖u‖⟫ u/‖u‖ = ‖x‖/‖u‖ ⟪v, u⟫ u
  rcases eq_or_ne x 0 with rfl | hx
  · have hT0 : T = 0 := LinearMap.ext fun v => by rw [hT, smul_zero, LinearMap.zero_apply]
    rw [hT0, LinearMap.comp_zero, ← eq_sqrt LinearMap.isPositive_zero LinearMap.isPositive_zero
      (LinearMap.comp_zero _)]
    simp
  have hu' : (‖u‖ : 𝕜) ≠ 0 := by simpa using hu
  have hx' : (‖x‖ : 𝕜) ≠ 0 := by simpa using hx
  have hunit : ∀ w : V, w ≠ 0 → Orthonormal 𝕜 fun _ : Fin 1 => (‖w‖ : 𝕜)⁻¹ • w := fun w hw =>
    ⟨fun _ => norm_smul_inv_norm hw, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have hsvd : IsSVD T (fun _ : Fin 1 => ‖x‖ * ‖u‖) (fun _ => (‖u‖ : 𝕜)⁻¹ • u)
      (fun _ => (‖x‖ : 𝕜)⁻¹ • x) :=
    ⟨fun _ => mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hu), hunit u hu, hunit x hx,
      fun v => by
        rw [hT, Fin.sum_univ_one, inner_smul_left, map_inv₀, RCLike.conj_ofReal, smul_smul,
          smul_smul, RCLike.ofReal_mul]
        congr 1
        field_simp⟩
  rw [sqrt_adjoint_comp_self_apply_of_isSVD hsvd, Fin.sum_univ_one, inner_smul_left, map_inv₀,
    RCLike.conj_ofReal, smul_smul, smul_smul, RCLike.ofReal_mul, RCLike.ofReal_div]
  congr 1
  field_simp

/-- 7F.26 {lit}`T` is invertible iff there is a unique unitary {lit}`S` with
{lit}`T = S√(T*T)`. -/
theorem exercise_7F_26 (T : V →ₗ[𝕜] V) :
    Function.Bijective T ↔
      ∃! S : V →ₗ[𝕜] V, S ∈ unitary (V →ₗ[𝕜] V) ∧ T = S ∘ₗ sqrt (T∗ ∘ₗ T) := by
  -- => if T is invertable so is T∗T, and so is √(T∗T), thus if
  --    T = S₁ √(T∗T) = S₂ √(T∗T), then S₁ = S₂, which gives uniqueness of S.
  --    existence is the polar decomposition.
  -- <= (counterpositive) assume T is not invertible.
  --    that means at least one singular value is zero, say sₖ for some k
  --    polar decomposition is shown to use S that takes S ei = fi
  --    but because sₖ = 0, we can define S' s.t. S' ek = -fk and S' ei = fi for i ≠ k
  --    S' is unitary (orthonormal basis to orthonormal basis) and S' ≠ S,
  --    and still have T = S' √(T∗T), contradicting uniqueness.
  --    (formally S' = S Q with Q the reflection v ↦ v - 2⟨v, eₖ⟩eₖ, which works for any S)
  set R := sqrt (T∗ ∘ₗ T)
  have hRpos : R.IsPositive := sqrt_isPositive (adjoint_comp_self_isPositive T)
  have hRR : R ∘ₗ R = T∗ ∘ₗ T := sqrt_comp_sqrt (adjoint_comp_self_isPositive T)
  constructor
  · intro hT
    obtain ⟨S, hS, hTS⟩ := polarDecomposition T
    refine ⟨S, ⟨hS, hTS⟩, fun S' ⟨_, hTS'⟩ => ?_⟩
    -- √(T∗T) is injective: √(T∗T) v = 0 gives T∗T v = 0, so ‖T v‖² = ⟨T∗T v, v⟩ = 0
    have hinj : Function.Injective R := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h0 : T∗ (T v) = 0 := by
        rw [← LinearMap.comp_apply, ← hRR, LinearMap.comp_apply, hv, map_zero]
      have : ⟪T v, T v⟫_𝕜 = 0 := by rw [← LinearMap.adjoint_inner_right, h0, inner_zero_right]
      exact hT.1 (by rw [inner_self_eq_zero.mp this, map_zero])
    -- so √(T∗T) is surjective, and S' √(T∗T) = S √(T∗T) gives S' = S
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := LinearMap.injective_iff_surjective.mp hinj w
    rw [← LinearMap.comp_apply, ← hTS', hTS, LinearMap.comp_apply]
  · rintro ⟨S, ⟨hS, hTS⟩, huniq⟩
    by_contra hT
    -- some singular value sₖ is zero
    have hnotinj : ¬ Function.Injective T := fun h =>
      hT ⟨h, LinearMap.injective_iff_surjective.mp h⟩
    rw [injective_iff_singularValues_ne_zero] at hnotinj
    obtain ⟨k, hk⟩ : ∃ k, singularValues T k = 0 := by simpa using hnotinj
    set e := svdBasis T k
    have he : ⟪e, e⟫_𝕜 = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (svdBasis T).orthonormal.1 k]; simp
    -- √(T∗T) eₖ = 0 since ‖√(T∗T) eₖ‖² = ⟨T∗T eₖ, eₖ⟩ = sₖ² = 0
    have hRe : R e = 0 := by
      have : ⟪R e, R e⟫_𝕜 = 0 := by
        rw [hRpos.isSymmetric, ← LinearMap.comp_apply, hRR, adjComp_apply_svdBasis, hk]
        simp
      exact inner_self_eq_zero.mp this
    -- the reflection Q v = v - 2⟨v, eₖ⟩eₖ
    set Q : V →ₗ[𝕜] V := 1 - (2 : 𝕜) • (innerₛₗ 𝕜 e).smulRight e
    have hQ : ∀ v, Q v = v - ((2 : 𝕜) * ⟪e, v⟫_𝕜) • e := fun v => by
      simp [Q, smul_smul]
    have hQu : Q ∈ unitary (V →ₗ[𝕜] V) := by
      rw [LADR.Section_7D.mem_unitary_iff_isometry, LADR.Section_7D.isometry_iff_inner]
      intro x y
      simp only [hQ, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, he,
        map_mul, inner_conj_symm, map_ofNat]
      ring
    -- Q fixes the range of √(T∗T), which is orthogonal to eₖ
    have hQR : Q ∘ₗ R = R := LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, hQ, ← hRpos.isSymmetric, hRe, inner_zero_left, mul_zero,
        zero_smul, sub_zero]
    -- so S Q is another unitary with T = (S Q) √(T∗T)
    have hSQ := huniq (S ∘ₗ Q) ⟨mul_mem hS hQu, by rw [LinearMap.comp_assoc, hQR, hTS]⟩
    -- but S Q eₖ = -S eₖ ≠ S eₖ
    have h1 : S (Q e) = S e := by rw [← LinearMap.comp_apply, hSQ]
    rw [hQ, he, mul_one, map_sub, map_smul, sub_eq_self, smul_eq_zero] at h1
    have h2 : ⟪S e, S e⟫_𝕜 = 1 := by rw [inner_map_map_of_unitary hS, he]
    rcases h1 with h1 | h1
    · norm_num at h1
    · rw [h1, inner_zero_left] at h2
      exact zero_ne_one h2

/-- 7F.27(a) Given an SVD {lit}`T v = ∑ sₖ⟨v, eₖ⟩fₖ` over orthonormal bases, the operator
{lit}`S v = ∑ ⟨v, eₖ⟩fₖ` is unitary and {lit}`‖T − S‖ = max |sₖ − 1|`. -/
theorem exercise_7F_27a (T : V →ₗ[𝕜] V) (e f : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V)
    (hT : ∀ v, T v = ∑ k, (singularValues T k : 𝕜) • ⟪e k, v⟫_𝕜 • f k)
    (S : V →ₗ[𝕜] V) (hS : ∀ v, S v = ∑ k, ⟪e k, v⟫_𝕜 • f k) :
    S ∈ unitary (V →ₗ[𝕜] V) ∧ opNorm (T - S) = ⨆ k, |singularValues T k - 1| := by
  -- with aₖ = ⟨v, eₖ⟩: ‖S v‖² = ‖S (∑ k, ak ek)‖² = ‖∑ k, ak fk‖² = ∑k, |a_k|² = ‖v‖²
  -- (f orthonormal, then e an orthonormal basis), so S is unitary.
  -- ‖(T - S)v‖² = ‖∑ k, (sₖ - 1) ⟪e k, v⟫_𝕜 • f k‖²
  -- = ∑ k, |sₖ - 1|² |⟪e k, v⟫_𝕜|² (since fk is orthonormal)
  -- ≤ max k, |sₖ - 1|² ∑ k, |⟪e k, v⟫_𝕜|² = (max k, |sₖ - 1|²) ‖v‖²
  -- thus ‖(T - S)‖ ≤ max k, |sₖ - 1|
  -- for equality just take v = eₖ for the k that achieves the maximum.
  -- (if V = {0} both sides are 0)
  set s := singularValues T
  have hD : ∀ v, (T - S) v = ∑ k, (((s k - 1 : ℝ) : 𝕜) * ⟪e k, v⟫_𝕜) • f k := fun v => by
    rw [LinearMap.sub_apply, hT, hS, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, ← sub_smul, RCLike.ofReal_sub, RCLike.ofReal_one, sub_mul, one_mul]
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [LADR.Section_7D.mem_unitary_iff_isometry, LADR.Section_7D.isometry_iff_norm]
    intro v
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hS, norm_sum_smul_sq f.orthonormal,
      e.sum_sq_norm_inner_right]
  · have hM : 0 ≤ ⨆ k, |s k - 1| := Real.iSup_nonneg fun k => abs_nonneg _
    refine (opNorm_le_iff hM).mpr fun v => ?_
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, hD,
      norm_sum_smul_sq f.orthonormal, ← e.sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, mul_pow, RCLike.norm_ofReal]
    gcongr
    exact le_ciSup (f := fun k => |s k - 1|) (Finite.bddAbove_range _) k
  · rcases isEmpty_or_nonempty (Fin (finrank 𝕜 V)) with h | h
    · rw [Real.iSup_of_isEmpty]
      exact opNorm_nonneg _
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k => |s k - 1|)
    have hek : (T - S) (e k) = ((s k - 1 : ℝ) : 𝕜) • f k := by
      rw [hD]
      simp [orthonormal_iff_ite.mp e.orthonormal]
    have h1 := opNorm_apply_le (T - S) (e k)
    rwa [hek, norm_smul, f.orthonormal.1, e.orthonormal.1, mul_one, mul_one, RCLike.norm_ofReal,
      hk] at h1

/-- 7F.27(b) That {lit}`S` is a closest unitary operator to {lit}`T`. -/
theorem exercise_7F_27b (T : V →ₗ[𝕜] V) (e f : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V)
    (hT : ∀ v, T v = ∑ k, (singularValues T k : 𝕜) • ⟪e k, v⟫_𝕜 • f k)
    (S : V →ₗ[𝕜] V) (hS : ∀ v, S v = ∑ k, ⟪e k, v⟫_𝕜 • f k)
    (E : V →ₗ[𝕜] V) (hE : E ∈ unitary (V →ₗ[𝕜] V)) :
    opNorm (T - S) ≤ opNorm (T - E) := by
  -- ‖T - E‖ ≥ ‖(T - E) eₖ‖ for all k
  -- ≥ |‖T ek‖ - ‖E ek‖| = |‖sₖ fₖ‖ - 1| = |sₖ - 1|
  -- so ‖T - E‖ ≥ max k |s k - 1| = ‖T - S‖
  rw [(exercise_7F_27a T e f hT S hS).2]
  rcases isEmpty_or_nonempty (Fin (finrank 𝕜 V)) with h | h
  · rw [Real.iSup_of_isEmpty]
    exact opNorm_nonneg _
  refine ciSup_le fun k => ?_
  have hTe : T (e k) = (singularValues T k : 𝕜) • f k := by
    rw [hT]
    simp [orthonormal_iff_ite.mp e.orthonormal]
  have hEe : ‖E (e k)‖ = 1 := by
    rw [(LADR.Section_7D.isometry_iff_norm E).mp
      ((LADR.Section_7D.mem_unitary_iff_isometry E).mp hE), e.orthonormal.1]
  calc |singularValues T k - 1| = |‖T (e k)‖ - ‖E (e k)‖| := by
        rw [hTe, hEe, norm_smul, f.orthonormal.1, mul_one, RCLike.norm_ofReal,
          abs_of_nonneg (singularValues_nonneg T k)]
    _ ≤ ‖T (e k) - E (e k)‖ := abs_norm_sub_norm_le _ _
    _ ≤ opNorm (T - E) * ‖e k‖ := opNorm_apply_le (T - E) (e k)
    _ = opNorm (T - E) := by rw [e.orthonormal.1, mul_one]

/-- 7F.28 A "right" polar decomposition: {lit}`T = √(T T*) ∘ S` for a unitary
{lit}`S`. -/
theorem exercise_7F_28 (T : V →ₗ[𝕜] V) :
    ∃ S : V →ₗ[𝕜] V, S ∈ unitary (V →ₗ[𝕜] V) ∧ T = sqrt (T ∘ₗ T∗) ∘ₗ S := by
  -- follow the proof of the left polar decomposition
  -- Take T = ∑k, sₖ ⟪e k, -⟫ f k as in the singular value decomposition
  -- extend ek and fk to full orthonormal bases of V
  -- TT⋆ = ∑k, sₖ² ⟪f k, -⟫ f k
  -- √(TT⋆) = ∑k, sₖ ⟪f k, -⟫ f k
  -- if S is the change of basis from e to f, matrix
  -- i.e. S = ∑k, ⟪e k, -⟫ f k, the √TT∗ S =
  -- = ∑k, sₖ ⟪e k, -⟫ f k = T
  -- (shorter proof from Claude apply polar to T∗)
  set e := svdBasis T
  set s := singularValues T
  -- extend the fₖ (sₖ ≠ 0) to an orthonormal basis f
  obtain ⟨f, hf⟩ := exists_orthonormalBasis_extending_svdImage T {i | s i ≠ 0} fun _ h => h
  have hTe : ∀ k, T (e k) = (s k : 𝕜) • f k := fun k => by
    by_cases hk : s k = 0
    · have : ‖T (e k)‖ = 0 := by exact (norm_image_svdBasis T k).trans hk
      rw [norm_eq_zero.mp this, hk, RCLike.ofReal_zero, zero_smul]
    · rw [svdBasis_image_eq, hf k hk]
  -- T = ∑k, sₖ ⟪e k, -⟫ f k
  have hT : ∀ v, T v = ∑ k, (s k : 𝕜) • ⟪e k, v⟫_𝕜 • f k := fun v => by
    conv_lhs => rw [← e.sum_repr' v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hTe, smul_comm]
  -- T∗ = ∑k, sₖ ⟪f k, -⟫ e k, so √(TT⋆) = √(T∗∗T∗) = ∑k, sₖ ⟪f k, -⟫ f k
  have hT' : ∀ w, T∗ w = ∑ k, (s k : 𝕜) • ⟪f k, w⟫_𝕜 • e k := fun w => by
    refine ext_inner_left 𝕜 fun v => ?_
    rw [LinearMap.adjoint_inner_right, inner_sum, hT v, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      RCLike.conj_ofReal, inner_conj_symm]
    ring
  have hsqrt : ∀ w, sqrt (T ∘ₗ T∗) w = ∑ k, (s k : 𝕜) • ⟪f k, w⟫_𝕜 • f k := fun w => by
    have h := sqrt_adjoint_comp_self_apply_of_sum (singularValues_nonneg T) f.orthonormal
      e.orthonormal hT' w
    rwa [LinearMap.adjoint_adjoint] at h
  -- S = ∑k, ⟪e k, -⟫ f k is unitary (as in 27(a))
  let S : V →ₗ[𝕜] V := ∑ k, (innerₛₗ 𝕜 (e k)).smulRight (f k)
  have hS : ∀ v, S v = ∑ k, ⟪e k, v⟫_𝕜 • f k := fun v => by simp [S]
  refine ⟨S, (exercise_7F_27a T e f hT S hS).1, LinearMap.ext fun v => ?_⟩
  -- √(TT∗) S v = ∑k, sₖ ⟪f k, S v⟫ f k = ∑k, sₖ ⟪e k, v⟫ f k = T v
  rw [LinearMap.comp_apply, hsqrt, hT]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hS, f.orthonormal.inner_right_fintype]

/-- 7F.29(a) There is a unitary {lit}`S` with {lit}`T T* = S (T* T) S*`. -/
theorem exercise_7F_29a (T : V →ₗ[𝕜] V) :
    ∃ S : V →ₗ[𝕜] V, S ∈ unitary (V →ₗ[𝕜] V) ∧
      T ∘ₗ T∗ =
        S ∘ₗ (T∗ ∘ₗ T) ∘ₗ S∗ := by
  -- T = S√(T∗ T)
  -- thus T T∗ = S √(T∗ T) (√(T∗ T))* S∗ = S √T∗T √(T∗ T)∗ S∗
  -- = S (T∗ T) S∗
  -- we use the fact that √T∗ = (√T)∗
  obtain ⟨S, hS, hTS⟩ := polarDecomposition T
  refine ⟨S, hS, ?_⟩
  set R := sqrt (T∗ ∘ₗ T)
  have hRpos : R.IsPositive := sqrt_isPositive (adjoint_comp_self_isPositive T)
  have hRR : R ∘ₗ R = T∗ ∘ₗ T := sqrt_comp_sqrt (adjoint_comp_self_isPositive T)
  have hRs : R∗ = R := ((LinearMap.isSymmetric_iff_isSelfAdjoint R).mp hRpos.isSymmetric).star_eq
  rw [← hRR, hTS, LinearMap.adjoint_comp, hRs]
  simp only [LinearMap.comp_assoc]

/-- 7F.29(b) {lit}`T` and {lit}`T*` have the same singular values. -/
theorem exercise_7F_29b (T : V →ₗ[𝕜] V) :
    singularValues T∗ = singularValues T := by
  -- singular values of T∗ are sqroots of eigenvalues of TT∗
  -- singular values of T are sqroots of eigenvalues of T∗T
  -- using a) we can show that TT∗ and T∗T have the same nonzero eigenvalues
  -- TT∗v = λv then ST∗TS∗v = λv, then T∗T (S∗v) = λ (S∗v)
  -- conversely same observing as consequence of a) S∗ TT∗ S = T∗T
  -- (multiplicities: if e₁, …, eₙ is an orthonormal eigenbasis of T∗T, then S e₁, …, S eₙ is
  -- an orthonormal eigenbasis of TT∗ with the same eigenvalues, since TT∗ S eₖ = S T∗T eₖ)
  obtain ⟨S, hS, h⟩ := exercise_7F_29a T
  set e := svdBasis T
  set s := singularValues T
  have hon : Orthonormal 𝕜 (S ∘ e) := orthonormal_comp_unitary e.orthonormal hS
  let b := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hSS : S∗ ∘ₗ S = 1 := ((LADR.Section_7D.mem_unitary_iff_adjoint S).mp hS).1
  have hb : ∀ i, (T∗∗ ∘ₗ T∗) (b i) = ((s i ^ 2 : ℝ) : 𝕜) • b i := fun i => by
    have : S∗ (S (e i)) = e i := by rw [← LinearMap.comp_apply, hSS, Module.End.one_apply]
    rw [LinearMap.adjoint_adjoint, h, OrthonormalBasis.coe_mk, Function.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, this, adjComp_apply_svdBasis, map_smul]
  have hd : Antitone fun i => s i ^ 2 := fun i j hij =>
    pow_le_pow_left₀ (singularValues_nonneg T j) (singularValues_antitone T hij) 2
  have hl := ofFn_singularValues_of_orthonormalBasis T∗ b _ hd hb
  have hsq : ∀ i, Real.sqrt (s i ^ 2) = s i := fun i => Real.sqrt_sq (singularValues_nonneg T i)
  simp only [hsq] at hl
  exact List.ofFn_injective hl

/-- 7F.30 Uniqueness of the positive factor: if {lit}`S` is unitary, {lit}`R` is
positive, and {lit}`T = S R`, then {lit}`R = √(T* T)`. -/
theorem exercise_7F_30 {T S R : V →ₗ[𝕜] V} (hS : S ∈ unitary (V →ₗ[𝕜] V)) (hR : R.IsPositive)
    (hT : T = S ∘ₗ R) : R = sqrt (T∗ ∘ₗ T) := by
  -- S∗ T = R, then R^2 = R∗ R = T∗ S S∗ T = T∗ T, so R = √(T∗ T)
  obtain ⟨hSS, hSS'⟩ := (LADR.Section_7D.mem_unitary_iff_adjoint S).mp hS
  have hRs : R∗ = R := ((LinearMap.isSymmetric_iff_isSelfAdjoint R).mp hR.isSymmetric).star_eq
  have hSR : S∗ ∘ₗ T = R := by
    rw [hT, ← LinearMap.comp_assoc, hSS]
    rfl
  have hRR : R ∘ₗ R = T∗ ∘ₗ T :=
    calc R ∘ₗ R = R∗ ∘ₗ R := by rw [hRs]
      _ = (S∗ ∘ₗ T)∗ ∘ₗ (S∗ ∘ₗ T) := by rw [hSR]
      _ = T∗ ∘ₗ (S ∘ₗ S∗) ∘ₗ T := by
        rw [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
        simp only [LinearMap.comp_assoc]
      _ = T∗ ∘ₗ T := by rw [hSS']; rfl
  exact eq_sqrt (adjoint_comp_self_isPositive T) hR hRR

/-- 7F.31 Over {lit}`ℂ`, a normal {lit}`T` has a polar decomposition {lit}`T = SR`
where {lit}`S` and {lit}`R = √(T*T)` are simultaneously diagonalizable. -/
theorem exercise_7F_31 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) (hN : IsStarNormal T) :
    ∃ (S : E →ₗ[ℂ] E) (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E),
      S ∈ unitary (E →ₗ[ℂ] E) ∧ T = S ∘ₗ sqrt (T∗ ∘ₗ T) ∧
        (LinearMap.toMatrixOrthonormal b S).IsDiag ∧
        (LinearMap.toMatrixOrthonormal b (sqrt (T∗ ∘ₗ T))).IsDiag := by
  -- by spectral theorem, take an orthobasis ei that diagonalizes T.
  -- thus it also diagonalizes T∗ and hence √(T∗ T) simultaneously.
  -- Then T ei = λi ei for some λi and √(T∗ T) ei = |λi| ei.
  -- We will construct S by defining its action on the orthonormal basis ei: if λi ≠ 0
  -- set S ei = λi / |λi| ei; if λi = 0, S ei = ei
  -- clearly S is also diagonal in the basis ei.
  -- also ‖S ei‖ = 1 for all i, and ⟪S ei, S ej⟫ = ⟪ei, ej⟫ for all i, j, so S is unitary.
  -- finally show T = S √T∗T by showing that it is true on all ei, thus extends to all v.
  obtain ⟨n, e, he₀⟩ := LADR.Section_7B.complex_spectral T hN
  have hn : n = finrank ℂ E := by rw [Module.finrank_eq_card_basis e.toBasis, Fintype.card_fin]
  subst hn
  set μ := fun i => ⟪e i, T (e i)⟫_ℂ
  have he : ∀ i, T (e i) = μ i • e i := he₀
  set R := sqrt (T∗ ∘ₗ T)
  have hRpos : R.IsPositive := sqrt_isPositive (adjoint_comp_self_isPositive T)
  -- T∗ eᵢ = conj λᵢ eᵢ (T normal), so T∗T eᵢ = |λᵢ|² eᵢ and √(T∗ T) eᵢ = |λᵢ| eᵢ
  have hR : ∀ i, R (e i) = (‖μ i‖ : ℂ) • e i := fun i => by
    have hadj := (LADR.Section_7A.eigenvector_adjoint hN (e i) (μ i)).mp (he i)
    have h2 : (R ∘ₗ R) (e i) = ((‖μ i‖ ^ 2 : ℝ) : ℂ) • e i := by
      rw [sqrt_comp_sqrt (adjoint_comp_self_isPositive T), LinearMap.comp_apply, he, map_smul,
        hadj, smul_smul, RCLike.mul_conj, Complex.ofReal_pow]
      rfl
    rw [sqrt_eigenvector hRpos h2]
    congr 2
    exact Real.sqrt_sq (norm_nonneg _)
  -- S eᵢ = λᵢ / |λᵢ| eᵢ if λᵢ ≠ 0, and S eᵢ = eᵢ if λᵢ = 0
  set c : Fin (finrank ℂ E) → ℂ := fun i => if μ i = 0 then 1 else μ i / (‖μ i‖ : ℂ)
  have hc : ∀ i, ‖c i‖ = 1 := fun i => by
    by_cases h : μ i = 0
    · simp [c, h]
    · simp only [c, ite_eq_right h, norm_div, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.mpr h)
  set S := e.toBasis.constr ℂ fun i => c i • e i
  have hSe : ∀ i, S (e i) = c i • e i := fun i => by
    have h : S (e.toBasis i) = c i • e i := by simp [S]
    rwa [OrthonormalBasis.coe_toBasis] at h
  refine ⟨S, e, ?_, ?_, ?_, ?_⟩
  · -- ‖S eᵢ‖ = 1 and ⟪S eᵢ, S eⱼ⟫ = ⟪eᵢ, eⱼ⟫, so S is unitary
    rw [LADR.Section_7D.mem_unitary_iff_isometry,
      LADR.Section_7D.isometry_iff_orthonormal_image e S]
    simp only [hSe]
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
    split_ifs with h
    · subst h
      rw [mul_one, RCLike.conj_mul, hc]
      simp
    · simp
  · -- T = S √(T∗ T) on every eᵢ
    refine e.toBasis.ext fun i => ?_
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply]
    rw [he, hR, map_smul, hSe, smul_smul]
    congr 1
    by_cases h : μ i = 0
    · simp [c, h]
    · rw [show c i = μ i / (‖μ i‖ : ℂ) from ite_eq_right h,
        mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)]
  · rw [toMatrixOrthonormal_eq_diagonal e hSe]
    exact Matrix.isDiag_diagonal _
  · rw [toMatrixOrthonormal_eq_diagonal e hR]
    exact Matrix.isDiag_diagonal _

/-- 7F.32 For {lit}`T ≠ 0` with positive singular values {lit}`s₁, …, sₘ`, there is an
orthonormal basis {lit}`e₁, …, eₘ` of {lit}`(null T)⟂` for which {lit}`T(E(e₁/s₁, …, eₘ/sₘ))`
is the unit ball of {lit}`range T`. -/
theorem exercise_7F_32 (T : V →ₗ[𝕜] W) :
    ∃ e : OrthonormalBasis (Fin (finrank 𝕜 (LinearMap.range T))) 𝕜 (LinearMap.ker T)ᗮ,
      (T ∘ₗ (LinearMap.ker T)ᗮ.subtype) '' ellipsoid (𝕜 := 𝕜) (e ·)
          (fun k => 1 / singularValues T (Fin.castLE (LinearMap.finrank_range_le T) k)) =
        {w : W | w ∈ LinearMap.range T ∧ ‖w‖ < 1} := by
  -- take SVD of T = ∑ si ⟪·, ei⟫ fi
  -- the ei's corresponding to nonzero singular values form an orthonormal basis of (ker T)ᗮ
  -- if v is in kerT, then it is a linear combination of the ei, corresponding to zero singular values
  -- conversely T ei = si fi = 0 when si = 0, so ker T = span of the ei with si = 0
  -- thus the ei's corresponding to nonzero singular values span (ker T)ᗮ
  -- (they are the orthogonal complement of the others in the orthonormal basis e)
  -- v ∈ E(e₁/s₁, …, eₘ/sₘ) iff ∑i si² |⟪v, ei⟫|² < 1, i.e. v = ∑i (ai/si) ei with ∑i |ai|² < 1
  -- then T v = ∑i si ⟪v, ei⟫ fi = ∑i ai fi, and ‖T v‖² = ∑i |ai|² < 1 (fi orthonormal)
  -- conversely, for w ∈ range T with ‖w‖ < 1, w = ∑i ⟪w, fi⟫ fi (fi orthonormal basis of range T),
  -- so with ai = ⟪w, fi⟫ we have ∑i |ai|² = ‖w‖² < 1 and v = ∑i (ai/si) ei ∈ E maps to w
  -- thus T(E(e₁/s₁, …, eₘ/sₘ)) is exactly the unit ball in range T
  set e := svdBasis T
  set s := singularValues T
  set m := finrank 𝕜 (LinearMap.range T)
  have hmn : m ≤ finrank 𝕜 V := LinearMap.finrank_range_le T
  set ι : Fin m → Fin (finrank 𝕜 V) := Fin.castLE hmn
  -- s₁, …, sₘ are the nonzero singular values
  have hsne : ∀ k, s (ι k) ≠ 0 := fun k => (singularValues_ne_zero_iff T _).mpr k.2
  have hs0 : ∀ i : Fin (finrank 𝕜 V), m ≤ i → s i = 0 := fun i hi => by
    by_contra h
    exact absurd ((singularValues_ne_zero_iff T i).mp h) (by omega)
  -- ‖T v‖² = ∑ sᵢ² |⟪v, eᵢ⟫|², a sum over the nonzero singular values only
  have hnorm : ∀ x : V, ‖T x‖ ^ 2 = ∑ k : Fin m, s (ι k) ^ 2 * ‖⟪e (ι k), x⟫_𝕜‖ ^ 2 := by
    intro x
    have hmap := Finset.sum_map Finset.univ (Fin.castLEEmb hmn)
      (fun i => s i ^ 2 * ‖⟪e i, x⟫_𝕜‖ ^ 2)
    rw [norm_apply_sq_eq_sum]
    change _ = ∑ k, (fun i => s i ^ 2 * ‖⟪e i, x⟫_𝕜‖ ^ 2) (Fin.castLEEmb hmn k)
    rw [← hmap]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have him : m ≤ i := by
      by_contra h
      exact hi (Finset.mem_map.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hs0 i him]
    ring
  -- if v is in ker T, then ⟪eᵢ, v⟫ = 0 for sᵢ ≠ 0, so these eᵢ lie in (ker T)ᗮ
  have hperp : ∀ k, e (ι k) ∈ (LinearMap.ker T)ᗮ := fun k => by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have h0 := hnorm u
    rw [LinearMap.mem_ker.mp hu, norm_zero, zero_pow two_ne_zero, eq_comm,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h0
    have := h0 k (Finset.mem_univ _)
    rw [mul_eq_zero, pow_eq_zero_iff two_ne_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at this
    exact inner_eq_zero_symm.mp (this.resolve_left (hsne k))
  -- they are orthonormal, and there are m = dim (ker T)ᗮ of them
  let u : Fin m → (LinearMap.ker T)ᗮ := fun k => ⟨e (ι k), hperp k⟩
  have hon : Orthonormal 𝕜 u := by
    rw [orthonormal_iff_ite]
    intro k l
    simp only [u, Submodule.coe_inner, orthonormal_iff_ite.mp e.orthonormal]
    exact if_congr (Fin.castLE_injective hmn).eq_iff rfl rfl
  have hcard : Fintype.card (Fin m) = finrank 𝕜 (LinearMap.ker T)ᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker T)
    have h2 := LinearMap.finrank_range_add_finrank_ker T
    rw [Fintype.card_fin]
    omega
  let b := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have hb : ∀ k, (b k : V) = e (ι k) := fun k => by simp [b, u]
  refine ⟨b, ?_⟩
  -- v ∈ E(e₁/s₁, …, eₘ/sₘ) iff ∑ sᵢ² |⟪v, eᵢ⟫|² < 1 iff ‖T v‖ < 1
  have hmem : ∀ v : (LinearMap.ker T)ᗮ,
      v ∈ ellipsoid (𝕜 := 𝕜) (b ·) (fun k => 1 / s (ι k)) ↔ ‖T v‖ < 1 := by
    intro v
    simp only [ellipsoid, Set.mem_ofPred_eq]
    rw [← sq_lt_one_iff₀ (norm_nonneg _), hnorm]
    refine Iff.of_eq (congrArg (· < 1) (Finset.sum_congr rfl fun k _ => ?_))
    rw [Submodule.coe_inner, hb, one_div, inv_pow, div_inv_eq_mul, mul_comm]
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨LinearMap.mem_range_self T v, (hmem v).mp hv⟩
  · -- for w = T x ∈ range T, write x = y + z with y ∈ ker T, z ∈ (ker T)ᗮ: then T z = w
    rintro ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.ker T) x
    have hTy : T y = 0 := LinearMap.mem_ker.mp hy
    rw [map_add, hTy, zero_add] at hx
    refine ⟨⟨z, hz⟩, (hmem _).mpr hx, ?_⟩
    simp [hTy]

end LADR.Section_7F
