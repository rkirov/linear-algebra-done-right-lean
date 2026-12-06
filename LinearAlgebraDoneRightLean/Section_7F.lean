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

This section develops three families of consequences of the singular value
decomposition (Section 7E):

* the *norm of a linear map* and its basic properties (7.86–7.91);
* the *polar decomposition* (7.93), the flagship algebraic result: every operator
  factors as an isometry composed with the positive square root of {lit}`T* T`;
* the geometry of *ellipsoids*, *parallelepipeds*, *boxes*, and *volume* (7.95–7.111).

The norm and polar-decomposition results are proved in full, as is the headline
volume theorem 7.111 (proved measure-theoretically in 9C). Only Axler's
deliberately informal box/volume *definitions* 7.108–7.110 and a few set-geometry
image results remain in prose with reasons, as flagged below.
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

@[avoiding ContinuousLinearMap.le_opNorm]
theorem norm_apply_le_iSup_singularValues (T : V →ₗ[𝕜] W) (v : V) :
    ‖T v‖ ≤ (⨆ i, singularValues T i) * ‖v‖ := by
  set e := svdBasis T
  set M := ⨆ i, singularValues T i with hM
  have hbdd : BddAbove (Set.range (singularValues T)) := (Set.finite_range _).bddAbove
  have hM0 : 0 ≤ M := Real.iSup_nonneg (singularValues_nonneg T)
  -- 7.83 and Pythagoras: ‖T v‖² = ∑ sᵢ² |⟨v, eᵢ⟩|²
  have hnormsq : ‖T v‖ ^ 2 = ∑ i, (singularValues T i) ^ 2 * ‖⟪e i, v⟫_𝕜‖ ^ 2 := by
    have hTv : T v = ∑ i, ((singularValues T i : 𝕜) * ⟪e i, v⟫_𝕜) • svdImage T i := by
      rw [svd_apply T v]
      exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _)
    rw [hTv, norm_sum_smul_sq_subtype (svdImage_orthonormal T)
      (fun i hi => by simp only [ne_eq, not_not] at hi; simp [hi])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
  -- ≤ s₁² ∑ |⟨v, eᵢ⟩|² = s₁² ‖v‖²
  have hbound : ‖T v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [hnormsq, mul_pow, LADR.Section_6B.parseval e v, Finset.mul_sum]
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

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
/-- {lit}`opNorm T` is Axler's definition 7.86. -/
theorem opNorm_eq_sSup_closedBall (T : V →ₗ[𝕜] W) :
    opNorm T = sSup ((fun v => ‖T v‖) '' Metric.closedBall (0 : V) 1) := rfl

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
attained on the sphere. (When {lit}`V = 0` the sphere is empty and both sides are {lit}`0`.) -/
@[avoiding ContinuousLinearMap.sSup_sphere_eq_norm]
theorem opNorm_eq_sSup_sphere (T : V →ₗ[𝕜] W) :
    opNorm T = sSup ((fun v => ‖T v‖) '' Metric.sphere (0 : V) 1) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have hT : T = 0 := LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero]; rfl
    have hs : Metric.sphere (0 : V) 1 = ∅ := by
      ext v; simp [Subsingleton.elim v 0]
    rw [hs, Set.image_empty, Real.sSup_empty, opNorm_eq_zero]
    exact hT
  refine ((IsGreatest.csSup_eq ⟨?_, ?_⟩).symm)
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

/-! # 7.92 Best approximation by a linear map whose range has dimension {lit}`≤ k` -/

theorem svd_apply' (T : V →ₗ[𝕜] W) (v : V) :
    T v = ∑ j, ((singularValues T j : 𝕜) * ⟪svdBasis T j, v⟫_𝕜) • svdImage T j := by
  simp only [svd_apply T v, smul_smul]

/-- 7.92 {lit}`Tₖ v = s₁⟨v, e₁⟩f₁ + ⋯ + sₖ⟨v, eₖ⟩fₖ`. -/
noncomputable def truncSVD (T : V →ₗ[𝕜] W) (k : ℕ) : V →ₗ[𝕜] W :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (finrank 𝕜 V) => (j : ℕ) < k),
    (singularValues T j : 𝕜) •
      LinearMap.smulRight (innerₛₗ 𝕜 (svdBasis T j))
        (svdImage T j)

theorem truncSVD_apply (T : V →ₗ[𝕜] W) (k : ℕ) (v : V) :
    truncSVD T k v = ∑ j ∈ Finset.univ.filter (fun j : Fin (finrank 𝕜 V) => (j : ℕ) < k),
      ((singularValues T j : 𝕜) * ⟪svdBasis T j, v⟫_𝕜) •
        svdImage T j := by
  rw [truncSVD, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply, smul_smul]

theorem finrank_range_truncSVD_le (T : V →ₗ[𝕜] W) (k : ℕ) :
    finrank 𝕜 (LinearMap.range (truncSVD T k)) ≤ k := by
  classical
  have hsub : LinearMap.range (truncSVD T k) ≤
      Submodule.span 𝕜 ↑((Finset.univ.filter (fun j : Fin (finrank 𝕜 V) => (j : ℕ) < k)).image
        (fun j => svdImage T j)) := by
    rintro _ ⟨v, rfl⟩
    rw [truncSVD, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [LinearMap.smul_apply, LinearMap.smulRight_apply]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem (fun j => svdImage T j) hj))
  refine le_trans (le_trans (Submodule.finrank_mono hsub) (finrank_span_finset_le_card _))
    (le_trans Finset.card_image_le ?_)
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter (fun j : Fin (finrank 𝕜 V) => (j : ℕ) < k))
    (t := Finset.range k) Fin.val
    (fun j hj => by
      simp only [Finset.mem_coe, Finset.mem_filter] at hj
      exact Finset.mem_range.mpr hj.2)
    Fin.val_injective.injOn
  rwa [Finset.card_range] at h

/-- The squared norm of a partial SVD sum: {lit}`‖∑ⱼ [P j] sⱼ⟨eⱼ,v⟩ fⱼ‖² = ∑ⱼ [P j] sⱼ²‖⟨eⱼ,v⟩‖²`. -/
theorem partialSVD_normSq (T : V →ₗ[𝕜] W) (v : V) (P : Fin (finrank 𝕜 V) → Prop)
    [DecidablePred P] :
    ‖∑ j, (if P j then (singularValues T j : 𝕜) *
        ⟪svdBasis T j, v⟫_𝕜 else 0) • svdImage T j‖ ^ 2
      = ∑ j, if P j then (singularValues T j) ^ 2 *
          ‖⟪svdBasis T j, v⟫_𝕜‖ ^ 2 else 0 := by
  rw [norm_sum_smul_sq_subtype (svdImage_orthonormal T)
    (a := fun j => if P j then (singularValues T j : 𝕜) *
      ⟪svdBasis T j, v⟫_𝕜 else 0)
    (fun j hj => by simp only [ne_eq, not_not] at hj; simp [hj])]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hP
  · rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
  · simp

/-- The operator-norm upper bound from a pointwise bound. -/
theorem opNorm_le_of_forall {T : V →ₗ[𝕜] W} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, ‖T v‖ ≤ c * ‖v‖) : opNorm T ≤ c := by
  exact (opNorm_le_iff hc).mpr h

/-- `(T − Tₖ) v = ∑ⱼ [k ≤ j] sⱼ ⟨eⱼ,v⟩ fⱼ` (the tail of the SVD). -/
theorem sub_truncSVD_apply (T : V →ₗ[𝕜] W) (k : ℕ) (v : V) :
    (T - truncSVD T k) v = ∑ j : Fin (finrank 𝕜 V),
      (if k ≤ (j : ℕ) then (singularValues T j : 𝕜) *
        ⟪svdBasis T j, v⟫_𝕜 else 0) • svdImage T j := by
  rw [LinearMap.sub_apply, svd_apply', truncSVD_apply, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (j : ℕ) < k
  · rw [ite_eq_left h, ite_eq_right (not_le.mpr h), sub_self, zero_smul]
  · rw [ite_eq_right h, ite_eq_left (not_lt.mp h), sub_zero]

/-- `‖T v‖² = ∑ⱼ sⱼ² ‖⟨eⱼ,v⟩‖²`. -/
theorem normSq_apply (T : V →ₗ[𝕜] W) (v : V) :
    ‖T v‖ ^ 2 = ∑ j, (singularValues T j) ^ 2 *
      ‖⟪svdBasis T j, v⟫_𝕜‖ ^ 2 := by
  rw [svd_apply', norm_sum_smul_sq_subtype (svdImage_orthonormal T)
    (a := fun j => (singularValues T j : 𝕜) * ⟪svdBasis T j, v⟫_𝕜)
    (fun j hj => by simp only [ne_eq, not_not] at hj; simp [hj])]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]

/-- Upper bound: `opNorm (T − truncSVD T k) ≤ s_{k+1}`. -/
theorem opNorm_sub_truncSVD_le (T : V →ₗ[𝕜] W) {k : ℕ} (hk : k < finrank 𝕜 V) :
    opNorm (T - truncSVD T k) ≤ singularValues T ⟨k, hk⟩ := by
  classical
  refine opNorm_le_of_forall (singularValues_nonneg T _) fun v => ?_
  have key : ‖(T - truncSVD T k) v‖ ^ 2
      ≤ (singularValues T ⟨k, hk⟩) ^ 2 * ‖v‖ ^ 2 := by
    rw [sub_truncSVD_apply, partialSVD_normSq]
    calc ∑ j : Fin (finrank 𝕜 V), (if k ≤ (j : ℕ) then (singularValues T j) ^ 2 *
            ‖⟪svdBasis T j, v⟫_𝕜‖ ^ 2 else 0)
        ≤ ∑ j, (singularValues T ⟨k, hk⟩) ^ 2 *
            ‖⟪svdBasis T j, v⟫_𝕜‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            nlinarith [singularValues_nonneg T j,
              singularValues_nonneg T ⟨k, hk⟩,
              singularValues_antitone T
                (show (⟨k, hk⟩ : Fin (finrank 𝕜 V)) ≤ j from h)]
          · positivity
      _ = (singularValues T ⟨k, hk⟩) ^ 2 *
            ∑ j, ‖⟪svdBasis T j, v⟫_𝕜‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (singularValues T ⟨k, hk⟩) ^ 2 * ‖v‖ ^ 2 := by
          rw [(svdBasis T).sum_sq_norm_inner_right]
  have hb := Real.sqrt_le_sqrt key
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (singularValues_nonneg T _), Real.sqrt_sq (norm_nonneg _)] at hb

/-- Lower bound (achieved): `s_{k+1} ≤ opNorm (T − truncSVD T k)`, witnessed by {lit}`eₖ`. -/
theorem le_opNorm_sub_truncSVD (T : V →ₗ[𝕜] W) {k : ℕ} (hk : k < finrank 𝕜 V) :
    singularValues T ⟨k, hk⟩ ≤ opNorm (T - truncSVD T k) := by
  classical
  have hnorm : ‖(T - truncSVD T k) (svdBasis T ⟨k, hk⟩)‖
      = singularValues T ⟨k, hk⟩ := by
    rw [sub_truncSVD_apply, Finset.sum_eq_single (⟨k, hk⟩ : Fin (finrank 𝕜 V))]
    · rw [ite_eq_left (le_refl k), orthonormal_iff_ite.mp (svdBasis T).orthonormal, ite_eq_left rfl,
        mul_one, ← svdBasis_image_eq, norm_image_svdBasis]
    · intro j _ hj
      rw [orthonormal_iff_ite.mp (svdBasis T).orthonormal,
        ite_eq_right (fun hh => hj hh), mul_zero, ite_self, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have happ := opNorm_apply_le (T - truncSVD T k) (svdBasis T ⟨k, hk⟩)
  rw [hnorm, (svdBasis T).orthonormal.1 ⟨k, hk⟩, mul_one] at happ
  exact happ

/-- Lower bound: any {lit}`S` with {lit}`dim range S ≤ k` has `opNorm (T − S) ≥ s_{k+1}`.
Following Axler, {lit}`S e₁, …, S e_{k+1}` is linearly dependent, which gives a nonzero
{lit}`v = a₁e₁ + ⋯ + a_{k+1}e_{k+1}` with {lit}`S v = 0`; then `(T − S) v = T v` and
{lit}`‖T v‖ ≥ s_{k+1} ‖v‖`. -/
theorem le_opNorm_sub_of_rank_le (T : V →ₗ[𝕜] W) {k : ℕ} (hk : k < finrank 𝕜 V)
    (S : V →ₗ[𝕜] W) (hrank : finrank 𝕜 (LinearMap.range S) ≤ k) :
    singularValues T ⟨k, hk⟩ ≤ opNorm (T - S) := by
  classical
  have hle : k + 1 ≤ finrank 𝕜 V := hk
  set family := fun i : Fin (k + 1) => svdBasis T (Fin.castLE hle i) with hfam
  set W := Submodule.span 𝕜 (Set.range family) with hWdef
  have hli : LinearIndependent 𝕜 family :=
    (svdBasis T).orthonormal.linearIndependent.comp _
      (Fin.castLE_injective hle)
  -- Axler: `S e₁, …, S e_{k+1}` is a list of length `k + 1` in `range S`, which has dimension
  -- `≤ k`, so it is linearly dependent (2.22): `a₁ S e₁ + ⋯ + a_{k+1} S e_{k+1} = 0` with the
  -- `aᵢ` not all `0`.
  have hdep : ¬ LinearIndependent 𝕜
      (fun i => (⟨S (family i), LinearMap.mem_range_self S _⟩ : LinearMap.range S)) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨a, ha, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hdep
  -- `v = a₁ e₁ + ⋯ + a_{k+1} e_{k+1}` is nonzero, lies in `W`, and `S v = 0`
  set v := ∑ i, a i • family i with hv
  have hvne : v ≠ 0 := fun h0 => hi0 (Fintype.linearIndependent_iff.mp hli a h0 i0)
  have hSv : S v = 0 := by
    have := congrArg Subtype.val ha
    simpa [hv, map_sum, map_smul] using this
  have hvW : v ∈ W := Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hperp : ∀ j : Fin (finrank 𝕜 V), k + 1 ≤ (j : ℕ) →
      ⟪svdBasis T j, v⟫_𝕜 = 0 := by
    intro j hj
    refine Submodule.span_induction (p := fun w _ => ⟪svdBasis T j, w⟫_𝕜 = 0)
      ?_ ?_ ?_ ?_ hvW
    · rintro _ ⟨i, rfl⟩
      rw [hfam, orthonormal_iff_ite.mp (svdBasis T).orthonormal]
      refine ite_eq_right (fun h => ?_)
      have hji := h
      have hi := i.isLt
      rw [hji] at hj
      simp only [Fin.val_castLE] at hj
      omega
    · exact inner_zero_right _
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
  have hTvSq : (singularValues T ⟨k, hk⟩) ^ 2 * ‖v‖ ^ 2 ≤ ‖T v‖ ^ 2 := by
    rw [normSq_apply, ← (svdBasis T).sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hjk : (j : ℕ) < k + 1
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [singularValues_nonneg T ⟨k, hk⟩,
        singularValues_nonneg T j,
        singularValues_antitone T
          (show (j : Fin (finrank 𝕜 V)) ≤ ⟨k, hk⟩ from Nat.lt_succ_iff.mp hjk)]
    · rw [hperp j (not_lt.mp hjk), norm_zero]; simp
  have hTSv : ‖(T - S) v‖ = ‖T v‖ := by rw [LinearMap.sub_apply, hSv, sub_zero]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  have h1 : singularValues T ⟨k, hk⟩ * ‖v‖ ≤ ‖T v‖ := by
    rw [← Real.sqrt_sq (mul_nonneg (singularValues_nonneg T _) (norm_nonneg v)),
      ← Real.sqrt_sq (norm_nonneg (T v))]
    apply Real.sqrt_le_sqrt
    rw [mul_pow]; exact hTvSq
  have h2 := opNorm_apply_le (T - S) v
  rw [hTSv] at h2
  exact le_of_mul_le_mul_right (le_trans h1 h2) hvpos

theorem truncSVD_apply_svdBasis (T : V →ₗ[𝕜] W) (k : ℕ) {j : Fin (finrank 𝕜 V)}
    (hj : (j : ℕ) < k) : truncSVD T k (svdBasis T j) = (singularValues T j : 𝕜) • svdImage T j := by
  rw [truncSVD_apply, Finset.sum_eq_single j]
  · rw [orthonormal_iff_ite.mp (svdBasis T).orthonormal, ite_eq_left rfl, mul_one]
  · intro i _ hi
    rw [orthonormal_iff_ite.mp (svdBasis T).orthonormal, ite_eq_right hi, mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) h

/-- 7.92 {lit}`dim range Tₖ = k` when {lit}`k ≤ dim range T`. -/
theorem finrank_range_truncSVD (T : V →ₗ[𝕜] W) {k : ℕ}
    (hk : k ≤ finrank 𝕜 (LinearMap.range T)) :
    finrank 𝕜 (LinearMap.range (truncSVD T k)) = k := by
  refine le_antisymm (finrank_range_truncSVD_le T k) ?_
  have hkV := hk.trans (LinearMap.finrank_range_le T)
  have hne : ∀ i : Fin k, singularValues T (Fin.castLE hkV i) ≠ 0 := fun i =>
    (singularValues_ne_zero_iff T _).mpr (lt_of_lt_of_le i.2 hk)
  -- each `fⱼ = sⱼ⁻¹ Tₖ eⱼ` (`j < k`) lies in `range Tₖ`, and they are orthonormal
  have hmem : ∀ i : Fin k, svdImage T (Fin.castLE hkV i) ∈ LinearMap.range (truncSVD T k) :=
    fun i => ⟨(singularValues T (Fin.castLE hkV i) : 𝕜)⁻¹ • svdBasis T (Fin.castLE hkV i), by
      rw [map_smul, truncSVD_apply_svdBasis T k i.2, smul_smul,
        inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (hne i)), one_smul]⟩
  have hli : LinearIndependent 𝕜 (fun i : Fin k =>
      (⟨_, hmem i⟩ : LinearMap.range (truncSVD T k))) := by
    apply LinearIndependent.of_comp (LinearMap.range (truncSVD T k)).subtype
    exact (svdImage_orthonormal T).linearIndependent.comp (fun i => ⟨Fin.castLE hkV i, hne i⟩)
      (fun _ _ h => Fin.castLE_injective hkV (congrArg Subtype.val h))
  simpa using hli.fintype_card_le_finrank

/-- 7.92 Best approximation by a linear map whose range has dimension {lit}`≤ k`: for
{lit}`k < dim range T`, the minimum of {lit}`‖T − S‖` over {lit}`dim range S ≤ k` is
{lit}`s_{k+1}` (index {lit}`k` from {lit}`0`), and {lit}`Tₖ` has {lit}`dim range Tₖ = k`
and {lit}`‖T − Tₖ‖ = s_{k+1}`. -/
theorem isLeast_opNorm_sub (T : V →ₗ[𝕜] W) {k : ℕ} (hk : k < finrank 𝕜 (LinearMap.range T)) :
    IsLeast {r : ℝ | ∃ S : V →ₗ[𝕜] W, finrank 𝕜 (LinearMap.range S) ≤ k ∧ opNorm (T - S) = r}
        (singularValues T ⟨k, hk.trans_le (LinearMap.finrank_range_le T)⟩) ∧
      finrank 𝕜 (LinearMap.range (truncSVD T k)) = k ∧
      opNorm (T - truncSVD T k) = singularValues T ⟨k, hk.trans_le (LinearMap.finrank_range_le T)⟩ := by
  have hkV := hk.trans_le (LinearMap.finrank_range_le T)
  have hnorm := le_antisymm (opNorm_sub_truncSVD_le T hkV) (le_opNorm_sub_truncSVD T hkV)
  refine ⟨⟨⟨truncSVD T k, finrank_range_truncSVD_le T k, hnorm⟩, ?_⟩,
    finrank_range_truncSVD T hk.le, hnorm⟩
  rintro r ⟨S, hrank, rfl⟩
  exact le_opNorm_sub_of_rank_le T hkV S hrank

/-! # Polar Decomposition -/

/-! 7.93 Polar decomposition

Suppose {lit}`T ∈ ℒ(V)`. Then there is an isometry (unitary operator) {lit}`S` and
the positive operator {lit}`R = √(T* T)` (with {lit}`R ∘ R = T* T`) such that
{lit}`T = S ∘ R`.

*Construction* (Axler's). Let {lit}`e = svdBasis T` and let {lit}`fₖ = svdImage T k` be the
orthonormal image frame (7E). The operator {lit}`R v = s₁⟨v, e₁⟩e₁ + ⋯ + sₙ⟨v, eₙ⟩eₙ` is
positive (its matrix in {lit}`e` is diagonal with nonnegative entries, 7.38) and
{lit}`R² = T* T` (both send {lit}`eₖ` to {lit}`sₖ² eₖ`), so it is {lit}`√(T* T)` (7.39), and
{lit}`(S ∘ R) eₖ = sₖ S eₖ`. Extending the orthonormal list
{lit}`{fₖ : sₖ ≠ 0}` to a full orthonormal basis {lit}`fFull` of {lit}`V`
({name}`Orthonormal.exists_orthonormalBasis_extension_of_card_eq`) and defining
{lit}`S eₖ = fFull k` makes {lit}`S` an isometry (it maps an orthonormal basis to
an orthonormal basis) with {lit}`(S ∘ R) eₖ = sₖ fₖ = T eₖ`. -/
theorem polarDecomposition (T : V →ₗ[𝕜] V) :
    ∃ S : V →ₗ[𝕜] V, Isometry S ∧ T = S ∘ₗ sqrt (T∗ ∘ₗ T) := by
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
  refine ⟨S, hSiso, ?_⟩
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

/-- 7.93 packaged with the unitary predicate: for {lit}`T ∈ ℒ(V)` there is a
unitary {lit}`S` with {lit}`T = S √(T* T)`. -/
theorem polarDecomposition_unitary (T : V →ₗ[𝕜] V) :
    ∃ S : V →ₗ[𝕜] V, S ∈ unitary (V →ₗ[𝕜] V) ∧ T = S ∘ₗ sqrt (T∗ ∘ₗ T) := by
  obtain ⟨S, hS, hT⟩ := polarDecomposition T
  exact ⟨S, (mem_unitary_iff_isometry S).mpr hS, hT⟩

/-! # Operators Applied to Ellipsoids and Parallelepipeds -/

/-! 7.95 Definition: ball, {lit}`B`

The ball {lit}`B` in {lit}`V` of radius {lit}`1` centered at {lit}`0`. -/
def ball : Set V := {v : V | ‖v‖ < 1}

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

/-! 7.99 Invertible operator takes the ball to an ellipsoid.

For invertible {lit}`T` with SVD {lit}`T v = ∑ sₖ ⟨v, eₖ⟩ fₖ`,
{lit}`T(B) = E(s₁ f₁, …, sₙ fₙ)`. The proof rests on the coordinate identity
{lit}`∑ ‖⟨T v, fₖ⟩‖² / sₖ² = ∑ ‖⟨v, eₖ⟩‖² = ‖v‖²` (from {name}`LADR.Section_7E.svd_apply`,
{lit}`⟪fₖ, T v⟫ = sₖ ⟪eₖ, v⟫`, and Parseval), so {lit}`T v` lies in the ellipsoid
exactly when {lit}`‖v‖ < 1`. -/
theorem image_ball_eq_ellipsoid (T : V →ₗ[𝕜] V) (hT : Function.Bijective T) :
    T '' ball = ellipsoid (𝕜 := 𝕜) (LADR.Section_7E.svdImage T) (LADR.Section_7E.singularValues T) := by
  set e := LADR.Section_7E.svdBasis T
  set s := LADR.Section_7E.singularValues T with hs
  set f := LADR.Section_7E.svdImage T with hf
  -- every singular value is nonzero (`T` injective)
  have hspos : ∀ k, s k ≠ 0 := by
    intro k
    rw [hs, ← LADR.Section_7E.norm_image_svdBasis T k, ne_eq, norm_eq_zero]
    intro h
    exact LADR.Section_7E.svdBasis_ne_zero T k (hT.injective (by rw [h, map_zero]))
  -- the `fₖ` are orthonormal (all indices are positive-singular-value indices)
  have hON : ∀ j k, ⟪f j, f k⟫_𝕜 = if j = k then 1 else 0 := by
    intro j k
    have h := orthonormal_iff_ite.mp (LADR.Section_7E.svdImage_orthonormal T)
      ⟨j, hspos j⟩ ⟨k, hspos k⟩
    simpa using h
  -- `⟪fₖ, T v⟫ = sₖ ⟪eₖ, v⟫`
  have hinner : ∀ (v : V) (k), ⟪f k, T v⟫_𝕜 = (s k : 𝕜) * ⟪e k, v⟫_𝕜 := by
    intro v k
    rw [LADR.Section_7E.svd_apply T v, inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_right, inner_smul_right, hON k k, ite_eq_left rfl, mul_one]
    · intro j _ hjk
      rw [inner_smul_right, inner_smul_right, hON k j, ite_eq_right (Ne.symm hjk), mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  -- the coordinate identity `∑ ‖⟪fₖ, T v⟫‖²/sₖ² = ‖v‖²`
  have hkey : ∀ v : V, ∑ k, ‖⟪f k, T v⟫_𝕜‖ ^ 2 / (s k) ^ 2 = ‖v‖ ^ 2 := by
    intro v
    rw [← (e).sum_sq_norm_inner_right v]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hinner v k, div_eq_iff (pow_ne_zero 2 (hspos k)), norm_mul, mul_pow,
      RCLike.norm_ofReal, sq_abs, mul_comm]
  ext w
  simp only [ball, ellipsoid, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [hkey v]
    exact pow_lt_one₀ (norm_nonneg v) hv two_ne_zero
  · intro hw
    obtain ⟨v, rfl⟩ := hT.surjective w
    rw [hkey v] at hw
    exact ⟨v, by nlinarith [norm_nonneg v], rfl⟩

/-- 7.99 An invertible operator maps the ball {lit}`B` onto an ellipsoid. -/
theorem isEllipsoid_image_ball (T : V →ₗ[𝕜] V) (hT : Function.Bijective T) :
    IsEllipsoid 𝕜 (T '' ball) := by
  have hne := (injective_iff_singularValues_ne_zero T).mp hT.injective
  have hon : Orthonormal 𝕜 (svdImage T) :=
    (svdImage_orthonormal T).comp (fun k => ⟨k, hne k⟩) fun _ _ h => congrArg Subtype.val h
  let f := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge
  refine ⟨f, singularValues T, fun k => lt_of_le_of_ne (singularValues_nonneg T k)
    (Ne.symm (hne k)), ?_⟩
  rw [image_ball_eq_ellipsoid T hT]
  congr 1
  funext k
  simp [f]

omit [FiniteDimensional 𝕜 V] in
/-- General principle behind 7.99/7.101: an invertible {lit}`S` acting diagonally on an
orthonormal basis ({lit}`⟨g k, S v⟩ = r k ⟨g k, v⟩`, all {lit}`r k ≠ 0`) carries the ball
onto the ellipsoid `E(r₁ g₁, …, rₙ gₙ)`. -/
theorem image_ball_eq_ellipsoid_of_diag {n : ℕ} (S : V →ₗ[𝕜] V) (hS : Function.Bijective S)
    (g : OrthonormalBasis (Fin n) 𝕜 V) (r : Fin n → ℝ) (hr : ∀ k, r k ≠ 0)
    (hSg : ∀ (v : V) (k), ⟪g k, S v⟫_𝕜 = (r k : 𝕜) * ⟪g k, v⟫_𝕜) :
    S '' ball = ellipsoid (𝕜 := 𝕜) (g ·) r := by
  have hkey : ∀ v : V, ∑ k, ‖⟪g k, S v⟫_𝕜‖ ^ 2 / (r k) ^ 2 = ‖v‖ ^ 2 := by
    intro v
    rw [← g.sum_sq_norm_inner_right v]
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
  image_ball_eq_ellipsoid_of_diag (stretchOp g r) (stretchOp_bijective g r hr) g r hr
    (fun v k => stretchOp_inner g r v k)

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

omit [FiniteDimensional 𝕜 V] in
/-- 7.104 An invertible operator takes parallelepipeds to parallelepipeds:
{lit}`T(u + P(v₁, …, vₙ)) = T u + P(T v₁, …, T vₙ)`. (The set equality is pure
linearity; invertibility of {lit}`T` is what makes {lit}`T v₁, …, T vₙ` a basis, so
the image is again a genuine parallelepiped.) -/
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

/-! 7.105 Definition: box

A *box* {lit}`u + P(r₁ e₁, …, rₙ eₙ)` is a parallelepiped whose defining edges are
positive multiples of an orthonormal basis. We express it as
{lit}`parallelepiped u (fun k => (rₖ : 𝕜) • e k)`. (7.106 gives pictures, omitted.) -/
def box {n : ℕ} (u : V) (r : Fin n → ℝ) (e : OrthonormalBasis (Fin n) 𝕜 V) : Set V :=
  parallelepiped (𝕜 := 𝕜) u (fun i => (r i : 𝕜) • e i)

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

/-! # Volume via Singular Values -/

/-! 7.108 Definition: volume of a box, 7.109 Definition: volume, 7.110 Example, and
7.111 volume changes by a factor of the product of the singular values.

Axler takes {lit}`𝐅 = 𝐑` and an intuitive (non-rigorous) notion of volume:
{lit}`volume(u + P(r₁ e₁, …, rₙ eₙ)) = r₁ ⋯ rₙ` (7.108), extended to arbitrary
subsets by approximation with disjoint boxes (7.109). The headline result 7.111
states that for invertible {lit}`T ∈ ℒ(V)` and {lit}`Ω ⊆ V`,
{lit}`volume T(Ω) = (s₁ ⋯ sₙ)(volume Ω)`, where {lit}`s₁ ⋯ sₙ = |det T|` (9.60/9.61).

The definitions 7.108/7.109 (volume of a box, and volume of a general set by box
approximation) and the example 7.110 stay in prose: Axler himself notes these
belong to analysis rather than linear algebra and works only with an intuitive
notion of volume. But the **headline theorem 7.111 is proved**, using measure
theory for {lit}`volume`: on {lit}`ℝⁿ` the additive Haar measure satisfies
{lit}`volume T(Ω) = (s₁ ⋯ sₙ) · volume Ω`, formalized as
{lit}`LADR.Section_9C.volume_image_eq_prod_singularValues` (the Haar
change-of-variables {name}`MeasureTheory.Measure.addHaar_image_linearMap`, 9.61,
with Jacobian {lit}`|det T|` rewritten as {lit}`∏ sᵢ` by 9.60). The linear-algebra
input 7.107 (boxes to boxes) is proved above as {lit}`image_box`. -/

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
  sorry

/-- 7F.2 For self-adjoint {lit}`T`, {lit}`‖T‖ = max{|λ| : λ eigenvalue of T}`. ({lit}`V ≠ 0`
so that the maximum exists.) -/
theorem exercise_7F_2 [Nontrivial V] (T : V →ₗ[𝕜] V) (hT : LinearMap.IsSymmetric T) :
    IsGreatest {r : ℝ | ∃ μ : 𝕜, HasEigenvalue T μ ∧ ‖μ‖ = r} (opNorm T) := by
  sorry

/-- 7F.2 The same for normal {lit}`T` over {lit}`ℂ`. -/
theorem exercise_7F_2_normal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : E →ₗ[ℂ] E) (hT : IsStarNormal T) :
    IsGreatest {r : ℝ | ∃ μ : ℂ, HasEigenvalue T μ ∧ ‖μ‖ = r} (opNorm T) := by
  sorry

/-- 7F.3 {lit}`‖T v‖ = ‖T‖ ‖v‖ ⟺ T* T v = ‖T‖² v`. -/
theorem exercise_7F_3 (T : V →ₗ[𝕜] W) (v : V) :
    ‖T v‖ = opNorm T * ‖v‖ ↔
      (T∗ ∘ₗ T) v = ((opNorm T ^ 2 : ℝ) : 𝕜) • v := by
  sorry

/-- 7F.4 If {lit}`‖T v‖ = ‖T‖ ‖v‖` and {lit}`⟨u, v⟩ = 0`, then
{lit}`⟨T u, T v⟩ = 0`. -/
theorem exercise_7F_4 (T : V →ₗ[𝕜] W) (v : V) (hv : ‖T v‖ = opNorm T * ‖v‖)
    (u : V) (huv : ⟪u, v⟫_𝕜 = 0) : ⟪T u, T v⟫_𝕜 = 0 := by
  sorry

/-- 7F.5 Submultiplicativity: for {lit}`T ∈ ℒ(V, U)` and {lit}`S ∈ ℒ(U, W)`,
{lit}`‖S T‖ ≤ ‖S‖ ‖T‖`. -/
theorem exercise_7F_5 {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
    [FiniteDimensional 𝕜 U] (T : V →ₗ[𝕜] U) (S : U →ₗ[𝕜] W) :
    opNorm (S ∘ₗ T) ≤ opNorm S * opNorm T := by
  sorry

/-- 7F.6 Counterexample: {lit}`‖ST‖ = ‖TS‖` can fail. -/
theorem exercise_7F_6 :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
      (S T : E →ₗ[𝕜] E), opNorm (S ∘ₗ T) = opNorm (T ∘ₗ S) := by
  sorry

/-- 7F.7 {lit}`d(S, T) = ‖S − T‖` is a metric on {lit}`ℒ(V, W)`. -/
theorem exercise_7F_7 :
    (∀ S T : V →ₗ[𝕜] W, opNorm (S - T) = 0 ↔ S = T) ∧
      (∀ S T : V →ₗ[𝕜] W, opNorm (S - T) = opNorm (T - S)) ∧
      (∀ S T R : V →ₗ[𝕜] W, opNorm (S - R) ≤ opNorm (S - T) + opNorm (T - R)) := by
  sorry

/-- 7F.8(a) If {lit}`‖I − T‖ < 1`, then {lit}`T` is invertible. -/
theorem exercise_7F_8a (T : V →ₗ[𝕜] V) (h : opNorm (1 - T) < 1) :
    Function.Bijective T := by
  sorry

/-- 7F.8(b) If {lit}`S` is invertible and {lit}`‖S − T‖ < 1/‖S⁻¹‖`, then {lit}`T`
is invertible. -/
theorem exercise_7F_8b (S : V ≃ₗ[𝕜] V) (T : V →ₗ[𝕜] V)
    (h : opNorm ((S : V →ₗ[𝕜] V) - T) < 1 / opNorm (S.symm : V →ₗ[𝕜] V)) :
    Function.Bijective T := by
  sorry

/-- 7F.9 Every operator is a limit of invertible operators: for every {lit}`ε > 0`
there is an invertible {lit}`S` with {lit}`0 < ‖T − S‖ < ε`. -/
theorem exercise_7F_9 (T : V →ₗ[𝕜] V) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : V →ₗ[𝕜] V, Function.Bijective S ∧ 0 < opNorm (T - S) ∧ opNorm (T - S) < ε := by
  sorry

/-- 7F.10 If {lit}`dim V > 1` and {lit}`T` is not invertible, {lit}`T` is a limit of
non-invertible operators. -/
theorem exercise_7F_10 (h : 1 < finrank 𝕜 V) (T : V →ₗ[𝕜] V)
    (hni : ¬ Function.Bijective T) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : V →ₗ[𝕜] V, ¬ Function.Bijective S ∧ 0 < opNorm (T - S) ∧ opNorm (T - S) < ε := by
  sorry

/-- 7F.11 Over {lit}`ℂ`, every operator is a limit of diagonalizable operators. -/
theorem exercise_7F_11 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : E →ₗ[ℂ] E,
      (∃ b : Module.Basis (Fin (finrank ℂ E)) ℂ E, ∀ i, ∃ μ : ℂ, S (b i) = μ • b i) ∧
        0 < opNorm (T - S) ∧ opNorm (T - S) < ε := by
  sorry

/-- 7F.12 For a positive operator {lit}`T`, {lit}`‖√T‖ = √‖T‖`. -/
theorem exercise_7F_12 {T : V →ₗ[𝕜] V} (hT : T.IsPositive) :
    opNorm (sqrt T) = Real.sqrt (opNorm T) := by
  sorry

/-- 7F.13 For positive operators {lit}`S, T`,
{lit}`‖S − T‖ ≤ max{‖S‖, ‖T‖} ≤ ‖S + T‖`. -/
theorem exercise_7F_13 {S T : V →ₗ[𝕜] V} (hS : S.IsPositive) (hT : T.IsPositive) :
    opNorm (S - T) ≤ max (opNorm S) (opNorm T) ∧
      max (opNorm S) (opNorm T) ≤ opNorm (S + T) := by
  sorry

/-- 7F.14 If {lit}`‖P_U − P_W‖ < 1`, then {lit}`dim U = dim W`. -/
theorem exercise_7F_14 (U W' : Submodule 𝕜 V)
    (h : opNorm ((U.starProjection : V →ₗ[𝕜] V) - (W'.starProjection : V →ₗ[𝕜] V)) < 1) :
    finrank 𝕜 U = finrank 𝕜 W' := by
  sorry

variable (𝕜) in
/-- The answer to 7F.15. -/
noncomputable def S_7F_15 : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 3) := sorry

/-- 7F.15 For {lit}`T(z₁,z₂,z₃) = (z₃, 2z₁, 3z₂)` on {lit}`𝔽³`, an explicit unitary
{lit}`S` with {lit}`T = S√(T*T)`. -/
theorem exercise_7F_15 (T : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 3))
    (hT : ∀ z : EuclideanSpace 𝕜 (Fin 3), T z = !₂[z 2, 2 * z 0, 3 * z 1]) :
    S_7F_15 𝕜 ∈ unitary (EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 3)) ∧
      T = S_7F_15 𝕜 ∘ₗ sqrt (T∗ ∘ₗ T) := by
  sorry

/-- 7F.16 If {lit}`S` is positive invertible, there is {lit}`δ > 0` such that every
self-adjoint {lit}`T` with {lit}`‖S − T‖ < δ` is positive. -/
theorem exercise_7F_16 (S : V →ₗ[𝕜] V) (hS : S.IsPositive) (hSinv : Function.Bijective S) :
    ∃ δ > 0, ∀ T : V →ₗ[𝕜] V, LinearMap.IsSymmetric T → opNorm (S - T) < δ →
      T.IsPositive := by
  sorry

/-- 7F.17 The functional {lit}`φ_u(v) = ⟨v, u⟩` has {lit}`‖φ_u‖ = ‖u‖`. -/
theorem exercise_7F_17 (u : V) : opNorm (innerₛₗ 𝕜 u) = ‖u‖ := by
  sorry

/-- 7F.18(a) For an orthonormal basis {lit}`e`,
{lit}`max ‖Teₖ‖ ≤ ‖T‖ ≤ (∑ ‖Teₖ‖²)^(1/2)`. -/
theorem exercise_7F_18a (T : V →ₗ[𝕜] W) (e : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V) :
    (∀ k, ‖T (e k)‖ ≤ opNorm T) ∧ opNorm T ≤ Real.sqrt (∑ k, ‖T (e k)‖ ^ 2) := by
  sorry

/-- 7F.18(b) {lit}`‖T‖ = (∑ ‖Teₖ‖²)^(1/2)` iff {lit}`dim range T ≤ 1`. -/
theorem exercise_7F_18b (T : V →ₗ[𝕜] W) (e : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V) :
    opNorm T = Real.sqrt (∑ k, ‖T (e k)‖ ^ 2) ↔ finrank 𝕜 (LinearMap.range T) ≤ 1 := by
  sorry

/-- 7F.19 The C-star identity {lit}`‖T* T‖ = ‖T‖²`, the starting point for the
theory of C-star-algebras. -/
@[avoiding ContinuousLinearMap.norm_adjoint_comp_self]
theorem exercise_7F_19 (T : V →ₗ[𝕜] W) :
    opNorm (T∗ ∘ₗ T) = opNorm T ^ 2 := by
  sorry

/-- 7F.20 For a normal operator {lit}`T` and {lit}`k ≥ 1`, {lit}`‖Tᵏ‖ = ‖T‖ᵏ`. -/
theorem exercise_7F_20 {T : V →ₗ[𝕜] V}
    (hT : T∗ ∘ₗ T = T ∘ₗ T∗) (k : ℕ) (hk : 0 < k) :
    opNorm (T ^ k) = opNorm T ^ k := by
  sorry

/-- 7F.21 If {lit}`dim V, dim W > 1`, the operator norm on {lit}`ℒ(V, W)` does not
come from an inner product. -/
theorem exercise_7F_21 (hV : 1 < finrank 𝕜 V) (hW : 1 < finrank 𝕜 W) :
    ¬ ∃ core : InnerProductSpace.Core 𝕜 (V →ₗ[𝕜] W),
      ∀ T : V →ₗ[𝕜] W, opNorm T = Real.sqrt (RCLike.re (core.inner T T)) := by
  sorry

/-- 7F.22 With {lit}`s₁ ≥ ⋯ ≥ sₙ` the singular values of {lit}`T` and {lit}`1 ≤ k ≤ n`,
{lit}`min{‖T|U‖ : dim U = k} = s_{n−k+1}` (0-indexed: entry {lit}`n − k`). -/
theorem exercise_7F_22 (T : V →ₗ[𝕜] W) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ finrank 𝕜 V) :
    IsLeast {r : ℝ | ∃ U : Submodule 𝕜 V, finrank 𝕜 U = k ∧ opNorm (T ∘ₗ U.subtype) = r}
      (singularValues T ⟨finrank 𝕜 V - k, by omega⟩) := by
  sorry

/-- 7F.23 Every {lit}`T ∈ ℒ(V, W)` is uniformly continuous. -/
theorem exercise_7F_23 (T : V →ₗ[𝕜] W) : UniformContinuous T := by
  sorry

/-- 7F.24 For invertible {lit}`T`, {lit}`‖T⁻¹‖ = ‖T‖⁻¹` iff {lit}`T/‖T‖` is
unitary. -/
theorem exercise_7F_24 (T : V ≃ₗ[𝕜] V) :
    opNorm (T.symm : V →ₗ[𝕜] V) = (opNorm (T : V →ₗ[𝕜] V))⁻¹ ↔
      ((opNorm (T : V →ₗ[𝕜] V))⁻¹ : 𝕜) • (T : V →ₗ[𝕜] V) ∈ unitary (V →ₗ[𝕜] V) := by
  sorry

/-- 7F.25 For {lit}`T v = ⟨v, u⟩ x` with {lit}`u ≠ 0`,
{lit}`√(T*T) v = (‖x‖/‖u‖) ⟨v, u⟩ u`. -/
theorem exercise_7F_25 (u x : V) (hu : u ≠ 0) (T : V →ₗ[𝕜] V)
    (hT : ∀ v, T v = ⟪u, v⟫_𝕜 • x) (v : V) :
    sqrt (T∗ ∘ₗ T) v =((((‖x‖ / ‖u‖ : ℝ) : 𝕜)) * ⟪u, v⟫_𝕜) • u := by
  sorry

/-- 7F.26 {lit}`T` is invertible iff there is a unique unitary {lit}`S` with
{lit}`T = S√(T*T)`. -/
theorem exercise_7F_26 (T : V →ₗ[𝕜] V) :
    Function.Bijective T ↔
      ∃! S : V →ₗ[𝕜] V, S ∈ unitary (V →ₗ[𝕜] V) ∧ T = S ∘ₗ sqrt (T∗ ∘ₗ T) := by
  sorry

/-- 7F.27(a) Given an SVD {lit}`T v = ∑ sₖ⟨v, eₖ⟩fₖ` over orthonormal bases, the operator
{lit}`S v = ∑ ⟨v, eₖ⟩fₖ` is unitary and {lit}`‖T − S‖ = max |sₖ − 1|`. -/
theorem exercise_7F_27a (T : V →ₗ[𝕜] V) (e f : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V)
    (hT : ∀ v, T v = ∑ k, (singularValues T k : 𝕜) • ⟪e k, v⟫_𝕜 • f k)
    (S : V →ₗ[𝕜] V) (hS : ∀ v, S v = ∑ k, ⟪e k, v⟫_𝕜 • f k) :
    S ∈ unitary (V →ₗ[𝕜] V) ∧ opNorm (T - S) = ⨆ k, |singularValues T k - 1| := by
  sorry

/-- 7F.27(b) That {lit}`S` is a closest unitary operator to {lit}`T`. -/
theorem exercise_7F_27b (T : V →ₗ[𝕜] V) (e f : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V)
    (hT : ∀ v, T v = ∑ k, (singularValues T k : 𝕜) • ⟪e k, v⟫_𝕜 • f k)
    (S : V →ₗ[𝕜] V) (hS : ∀ v, S v = ∑ k, ⟪e k, v⟫_𝕜 • f k)
    (E : V →ₗ[𝕜] V) (hE : E ∈ unitary (V →ₗ[𝕜] V)) :
    opNorm (T - S) ≤ opNorm (T - E) := by
  sorry

/-- 7F.28 A "right" polar decomposition: {lit}`T = √(T T*) ∘ S` for a unitary
{lit}`S`. -/
theorem exercise_7F_28 (T : V →ₗ[𝕜] V) :
    ∃ S : V →ₗ[𝕜] V, S ∈ unitary (V →ₗ[𝕜] V) ∧ T = sqrt (T ∘ₗ T∗) ∘ₗ S := by
  sorry

/-- 7F.29(a) There is a unitary {lit}`S` with {lit}`T T* = S (T* T) S*`. -/
theorem exercise_7F_29a (T : V →ₗ[𝕜] V) :
    ∃ S : V →ₗ[𝕜] V, S ∈ unitary (V →ₗ[𝕜] V) ∧
      T ∘ₗ T∗ =
        S ∘ₗ (T∗ ∘ₗ T) ∘ₗ S∗ := by
  sorry

/-- 7F.29(b) {lit}`T` and {lit}`T*` have the same singular values. -/
theorem exercise_7F_29b (T : V →ₗ[𝕜] V) :
    singularValues T∗ = singularValues T := by
  sorry

/-- 7F.30 Uniqueness of the positive factor: if {lit}`S` is unitary, {lit}`R` is
positive, and {lit}`T = S R`, then {lit}`R = √(T* T)`. -/
theorem exercise_7F_30 {T S R : V →ₗ[𝕜] V} (hS : S ∈ unitary (V →ₗ[𝕜] V)) (hR : R.IsPositive)
    (hT : T = S ∘ₗ R) : R = sqrt (T∗ ∘ₗ T) := by
  sorry

/-- 7F.31 Over {lit}`ℂ`, a normal {lit}`T` has a polar decomposition {lit}`T = SR`
where {lit}`S` and {lit}`R = √(T*T)` are simultaneously diagonalizable. -/
theorem exercise_7F_31 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) (hN : IsStarNormal T) :
    ∃ (S : E →ₗ[ℂ] E) (m : ℕ) (b : OrthonormalBasis (Fin m) ℂ E),
      S ∈ unitary (E →ₗ[ℂ] E) ∧ T = S ∘ₗ sqrt (T∗ ∘ₗ T) ∧
        (∀ i, ∃ μ : ℂ, S (b i) = μ • b i) ∧
        (∀ i, ∃ ν : ℂ, sqrt (T∗ ∘ₗ T) (b i) = ν • b i) := by
  sorry

/-- 7F.32 For {lit}`T ≠ 0` with positive singular values {lit}`s₁, …, sₘ`
({lit}`m = dim range T`), there is an orthonormal basis {lit}`e₁, …, eₘ` of {lit}`(null T)⟂`
(orthonormal, and {lit}`m = dim (null T)⟂`) for which {lit}`T(E(e₁/s₁, …, eₘ/sₘ))` is the
unit ball of {lit}`range T`. -/
theorem exercise_7F_32 (T : V →ₗ[𝕜] W) (hT : T ≠ 0) :
    ∃ e : Fin (finrank 𝕜 (LinearMap.range T)) → ((LinearMap.ker T)ᗮ : Submodule 𝕜 V),
      Orthonormal 𝕜 e ∧
      (T ∘ₗ (LinearMap.ker T)ᗮ.subtype) '' ellipsoid (𝕜 := 𝕜) e
          (fun k => 1 / singularValues T (Fin.castLE (LinearMap.finrank_range_le T) k)) =
        {w : W | w ∈ LinearMap.range T ∧ ‖w‖ < 1} := by
  sorry

end LADR.Section_7F
