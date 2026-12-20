module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linter.Style
public import LinearAlgebraDoneRightLean.Section_5D
public import LinearAlgebraDoneRightLean.Section_7C
public import LinearAlgebraDoneRightLean.Section_8A
public import LinearAlgebraDoneRightLean.Section_8B
public import CompanionHelper

/-!
# Axler, *Linear Algebra Done Right* (4e) — Section 8C: Consequences of Generalized Eigenspace Decomposition
-/

@[expose] public section

namespace LADR.Section_8C

open LADR.Section_5A (InvariantUnder)
open LADR.Section_7C (IsSquareRoot)
open LADR.Section_8A (IsGeneralizedEigenvector)
open Module.End (HasEigenvalue maxGenEigenspace)
open LinearMap (ker range)
open Module (Finite finrank)
open Polynomial (aeval X C)

universe u

variable {F : Type*} [Field F]
  {V : Type*} [AddCommGroup V] [Module F V]

/-! # Square Roots of Operators -/

/-- Axler's proof of 8.39, in polynomial form: for each {lit}`m ≥ 1` the
coefficients of {lit}`p = 1 + a₁z + ⋯` can be chosen one at a time so that
{lit}`p² − (1 + z)` has no terms below {lit}`zᵐ` (each step solves
{lit}`2aₖ + (terms in a₁, …, aₖ₋₁) = 0` for {lit}`aₖ`). -/
theorem exists_sq_sub_one_add_X_dvd (h2 : (2 : F) ≠ 0) {m : ℕ} (hm : 0 < m) :
    ∃ p : Polynomial F, p.coeff 0 = 1 ∧ X ^ m ∣ p ^ 2 - (1 + X) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨1, Polynomial.coeff_one_zero, ⟨-1, by ring⟩⟩
  | succ m hm ih =>
    obtain ⟨p, hp0, q, hq⟩ := ih
    set c := q.coeff 0 / 2 with hc
    have hX : X ∣ q - 2 * C c * p + C c ^ 2 * X ^ m := by
      rw [Polynomial.X_dvd_iff]
      have hm0 : ¬ (0 : ℕ) = m := by omega
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.mul_coeff_zero,
        Polynomial.coeff_X_pow, hp0, hm0, ↓reduceIte]
      simp [hc, mul_div_cancel₀ _ h2]
    obtain ⟨r, hr⟩ := hX
    refine ⟨p - C c * X ^ m, ?_, r, ?_⟩
    · have hm0 : ¬ (0 : ℕ) = m := by omega
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, hp0, hm0, ↓reduceIte,
        sub_zero]
    · linear_combination hq + X ^ m * hr

/-- 8.39 Identity plus nilpotent has a square root (Axler: over {lit}`ℝ` or
{lit}`ℂ`; any field with {lit}`2 ≠ 0`). The square root is the polynomial
{lit}`I + a₁T + ⋯ + aₘ₋₁Tᵐ⁻¹` given by the lemma above. -/
@[avoiding Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero]
theorem exists_isSquareRoot_one_add (h2 : (2 : F) ≠ 0) (T : V →ₗ[F] V)
    (hT : IsNilpotent T) : ∃ R : V →ₗ[F] V, IsSquareRoot R (1 + T) := by
  obtain ⟨m, hm⟩ := hT
  obtain ⟨p, -, q, hq⟩ := exists_sq_sub_one_add_X_dvd h2 (m := m + 1) (by omega)
  refine ⟨aeval T p, ?_⟩
  have h := congrArg (aeval T) hq
  rw [map_sub, map_pow, map_add, map_one, Polynomial.aeval_X, map_mul, map_pow,
    Polynomial.aeval_X, pow_succ T m, hm, zero_mul, zero_mul, sub_eq_zero] at h
  rw [IsSquareRoot, ← Module.End.mul_eq_comp, ← sq, h]

/-! 8.40 is the Taylor series {lit}`√(1 + x) = 1 + a₁x + a₂x² + ⋯`, used by Axler
only as motivation for the proof of 8.39. -/


open DirectSum in
/-- Build an operator on {lit}`M` from operators on the summands of an internal direct
sum: the glued {lit}`g` acts as {lit}`f i` on each summand {lit}`A i`. -/
theorem glue_endo {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {ι : Type*}
    [DecidableEq ι] (A : ι → Submodule R M) (hA : DirectSum.IsInternal A)
    (f : ∀ i, A i →ₗ[R] A i) :
    ∃ g : M →ₗ[R] M, ∀ i (x : A i), g (x : M) = (f i x : M) := by
  set e : (⨁ i, A i) ≃ₗ[R] M := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA with he
  have he_apply : ∀ y, e y = DirectSum.coeLinearMap A y := fun _ => rfl
  set D : (⨁ i, A i) →ₗ[R] (⨁ i, A i) :=
    DirectSum.toModule R ι _ (fun i => (DirectSum.lof R ι (fun i => A i) i) ∘ₗ f i) with hD
  refine ⟨e.toLinearMap ∘ₗ D ∘ₗ e.symm.toLinearMap, fun i x => ?_⟩
  have hex : e.symm (x : M) = DirectSum.lof R ι (fun i => A i) i x := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, he_apply,
      DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  show e (D (e.symm (x : M))) = (f i x : M)
  rw [hex, hD, DirectSum.toModule_lof, LinearMap.comp_apply, he_apply,
    DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]

open DirectSum in
/-- If on each summand of an internal direct sum {lit}`f i ∘ f i` agrees with {lit}`T`, then
gluing the {lit}`f i` produces a square root of {lit}`T` (the step Axler leaves to the
reader in 8.41). -/
theorem exists_sqComp_of_forall_restrict {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {ι : Type*} [DecidableEq ι] (A : ι → Submodule R M)
    (hA : DirectSum.IsInternal A) (T : M →ₗ[R] M) (f : ∀ i, A i →ₗ[R] A i)
    (hf : ∀ i (x : A i), (f i (f i x) : M) = T (x : M)) : ∃ R' : M →ₗ[R] M, R' ∘ₗ R' = T := by
  obtain ⟨g, hg⟩ := glue_endo A hA f
  refine ⟨g, ?_⟩
  set e : (⨁ i, A i) ≃ₗ[R] M := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA with he
  have he_apply : ∀ y, e y = DirectSum.coeLinearMap A y := fun _ => rfl
  have key : (g ∘ₗ g) ∘ₗ e.toLinearMap = T ∘ₗ e.toLinearMap := by
    refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
    have hei : e (DirectSum.lof R ι (fun i => A i) i x) = (x : M) := by
      rw [he_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hei]
    rw [hg i x, hg i (f i x)]
    exact hf i x
  ext v
  obtain ⟨w, rfl⟩ := e.surjective v
  exact LinearMap.congr_fun key w

/-- 8.41 Over {lit}`ℂ`, invertible operators have square roots. Axler: on each
{lit}`G(λₖ, T)`, {lit}`T = λₖ(I + Tₖ/λₖ)` with {lit}`Tₖ` nilpotent (8.22(b)) and
{lit}`λₖ ≠ 0`; a square root of {lit}`λₖ` times one of {lit}`I + Tₖ/λₖ` (8.39) is a
square root {lit}`Rₖ` of the restriction, and the {lit}`Rₖ` glue along the
decomposition 8.22(c). -/
theorem exists_isSquareRoot_of_isUnit {V : Type u} [AddCommGroup V] [Module ℂ V]
    [Finite ℂ V] (T : V →ₗ[ℂ] V) (hT : IsUnit T) : ∃ R : V →ₗ[ℂ] V, IsSquareRoot R T := by
  classical
  have hTb := (Module.End.isUnit_iff T).mp hT
  have hmaps : ∀ μ : ℂ, Set.MapsTo (T : Module.End ℂ V)
      (maxGenEigenspace T μ) (maxGenEigenspace T μ) :=
    fun μ => Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) μ
  have hper : ∀ μ : ℂ, ∃ fμ : (maxGenEigenspace T μ) →ₗ[ℂ] (maxGenEigenspace T μ),
      fμ ∘ₗ fμ = T.restrict (hmaps μ) := by
    intro μ
    by_cases hb : maxGenEigenspace T μ = ⊥
    · have : Subsingleton (maxGenEigenspace T μ) := by rw [hb]; infer_instance
      exact ⟨0, Subsingleton.elim _ _⟩
    · have hμ : μ ≠ 0 := by
        rintro rfl
        apply hb
        rw [Submodule.eq_bot_iff]
        intro x hx
        rw [Module.End.mem_maxGenEigenspace] at hx
        obtain ⟨k, hk⟩ := hx
        simp only [zero_smul, sub_zero] at hk
        have hTk : Function.Injective ⇑((T : Module.End ℂ V) ^ k) := by
          rw [Module.End.coe_pow]; exact hTb.injective.iterate k
        exact hTk (by rw [hk, map_zero])
      set N : (maxGenEigenspace T μ) →ₗ[ℂ] (maxGenEigenspace T μ) :=
        (LADR.Section_8B.invariantUnder_sub_smul T μ).restrict with hNval
      have hNnil : IsNilpotent N := LADR.Section_8B.isNilpotent_restrict_sub_smul T μ
      obtain ⟨S, hSc⟩ := exists_isSquareRoot_one_add two_ne_zero (μ⁻¹ • N) (hNnil.smul μ⁻¹)
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq μ (n := 2) (by norm_num)
      have hSc : S ∘ₗ S = 1 + μ⁻¹ • N := hSc
      have hTres : T.restrict (hmaps μ) = μ • 1 + N := by
        ext y
        show T (y : V) = μ • (y : V) + (T - μ • (1 : Module.End ℂ V)) (y : V)
        rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        abel
      refine ⟨z • S, ?_⟩
      rw [hTres, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← pow_two, hz, hSc,
        smul_add, smul_smul, mul_inv_cancel₀ hμ, one_smul]
  choose f hf using hper
  refine exists_sqComp_of_forall_restrict (fun μ : LADR.Section_8B.eigenvalues T =>
    maxGenEigenspace T μ) (LADR.Section_8B.isInternal_maxGenEigenspace T) T (fun μ => f μ)
    (fun μ x => ?_)
  rw [← LinearMap.comp_apply, hf μ]
  rfl

/-! Axler's closing remark: the same technique shows that over {lit}`ℂ` every
invertible operator has a {lit}`k`-th root for each positive integer {lit}`k`
(Exercise 3 is the case {lit}`k = 3`). -/

/-! # Jordan Form -/
section JordanBasis

variable {V : Type u} [AddCommGroup V] [Module F V] [Finite F V]

/-- The main step of Axler's proof of 8.45: if {lit}`Tᵐ = 0` and
{lit}`Tᵐ⁻¹u ≠ 0`, then {lit}`U = span(u, Tu, …, Tᵐ⁻¹u)` has the {lit}`T`-invariant
complement {lit}`W = {v : φ(Tᵏv) = 0 for k < m}`, where {lit}`φ(Tᵐ⁻¹u) ≠ 0`. -/
theorem nilpotent_cyclic_hasCompl (T : V →ₗ[F] V) (m : ℕ) (hm0 : 0 < m) (u : V)
    (hmop : (T ^ m : V →ₗ[F] V) = 0) (hu : (T ^ (m - 1)) u ≠ 0) :
    ∃ W : Submodule F V, (∀ x ∈ W, T x ∈ W) ∧
      IsCompl (Submodule.span F (Set.range (fun j : Fin m => (T ^ (j : ℕ)) u))) W ∧
      finrank F W + m = finrank F V := by
  classical
  set g : Fin m → V := fun j => (T ^ (j : ℕ)) u with hg
  set U := Submodule.span F (Set.range g) with hU
  have hvanish : ∀ l, m ≤ l → (T ^ l : V →ₗ[F] V) = 0 := fun l hl => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [add_comm, pow_add, hmop, mul_zero]
  have hUinv : ∀ x ∈ U, T x ∈ U := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨j, rfl⟩
      by_cases hj : (j : ℕ) + 1 < m
      · refine Submodule.subset_span ⟨⟨(j : ℕ) + 1, hj⟩, ?_⟩
        simp only [hg]
        rw [← Module.End.mul_apply, ← pow_succ']
      · have : (j : ℕ) + 1 = m := by omega
        have : T (g j) = 0 := by
          simp only [hg]
          rw [← Module.End.mul_apply, ← pow_succ', this, hmop, LinearMap.zero_apply]
        rw [this]; exact Submodule.zero_mem _
    · simp
    · intro y z _ _ hy hz; rw [map_add]; exact Submodule.add_mem _ hy hz
    · intro a y _ hy; rw [map_smul]; exact Submodule.smul_mem _ _ hy
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F V, φ ((T ^ (m - 1)) u) ≠ 0 := by
    by_contra h; push Not at h
    exact hu ((Module.forall_dual_apply_eq_zero_iff F _).mp h)
  set S : V →ₗ[F] (Fin m → F) := LinearMap.pi (fun k : Fin m => φ ∘ₗ (T ^ (k : ℕ))) with hS
  have hSapp : ∀ (x : V) (k : Fin m), S x k = φ ((T ^ (k : ℕ)) x) := by
    intro x k; simp [hS, LinearMap.pi_apply]
  set W := ker S with hW
  have hWinv : ∀ x ∈ W, T x ∈ W := by
    intro x hx
    rw [hW, LinearMap.mem_ker] at hx ⊢
    funext k
    rw [Pi.zero_apply, hSapp]
    have hxk : ∀ j : Fin m, φ ((T ^ (j : ℕ)) x) = 0 := fun j => by
      simpa [hSapp] using congrFun hx j
    have hTk : (T ^ (k : ℕ)) (T x) = (T ^ ((k : ℕ) + 1)) x := by
      rw [← Module.End.mul_apply, ← pow_succ]
    rw [hTk]
    by_cases hk : (k : ℕ) + 1 < m
    · exact hxk ⟨(k : ℕ) + 1, hk⟩
    · have hkm : (k : ℕ) + 1 = m := by omega
      rw [hkm, hvanish m le_rfl, LinearMap.zero_apply, map_zero]
  have hmu : (T ^ m) u = 0 := by rw [hmop, LinearMap.zero_apply]
  have hgLI : LinearIndependent F g := LADR.Section_8A.exercise_8A_2 T hm0 u hu hmu
  have hfU : finrank F U = m := by rw [hU, finrank_span_eq_card hgLI]; simp
  have hdisj : Disjoint U W := by
    rw [Submodule.disjoint_def]
    intro x hxU hxW
    rw [hW, LinearMap.mem_ker] at hxW
    have hSx : ∀ k : Fin m, φ ((T ^ (k : ℕ)) x) = 0 := fun k => by
      simpa [hSapp] using congrFun hxW k
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hxU
    by_contra hx0
    have hne : ∃ j : Fin m, c j ≠ 0 := by
      by_contra h; push Not at h
      exact hx0 (by rw [← hc]; simp [h])
    set sset := Finset.univ.filter (fun j : Fin m => c j ≠ 0) with hsset
    have hsne : sset.Nonempty := by
      obtain ⟨j, hj⟩ := hne; exact ⟨j, by simp [hsset, hj]⟩
    set i := sset.min' hsne with hidef
    have hilt : (i : ℕ) < m := i.isLt
    have hci : c i ≠ 0 := by have := sset.min'_mem hsne; simp [hsset] at this; exact this
    have hmin' : ∀ j : Fin m, j < i → c j = 0 := fun j hji => by
      by_contra hcj
      exact absurd (sset.min'_le j (by simp [hsset, hcj])) (not_le.mpr hji)
    have key : φ ((T ^ (m - 1 - (i : ℕ))) x) = c i * φ ((T ^ (m - 1)) u) := by
      rw [← hc, map_sum, map_sum, Finset.sum_eq_single i]
      · simp only [hg]
        rw [map_smul, map_smul, smul_eq_mul]
        congr 1
        rw [← Module.End.mul_apply, ← pow_add]
        have : m - 1 - (i : ℕ) + (i : ℕ) = m - 1 := by omega
        rw [this]
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · rw [hmin' j hlt]; simp
        · simp only [hg]
          rw [map_smul, map_smul, smul_eq_mul, ← Module.End.mul_apply, ← pow_add,
            hvanish _ (by omega : m ≤ m - 1 - (i : ℕ) + (j : ℕ))]
          simp
      · intro h; exact absurd (Finset.mem_univ i) h
    have hzero : φ ((T ^ (m - 1 - (i : ℕ))) x) = 0 := hSx ⟨m - 1 - (i : ℕ), by omega⟩
    rw [key] at hzero
    rcases mul_eq_zero.mp hzero with h | h
    · exact hci h
    · exact hφ h
  have hrn : finrank F (range S) + finrank F W = finrank F V := by
    rw [hW]; exact LinearMap.finrank_range_add_finrank_ker S
  have hrangele : finrank F (range S) ≤ m := by
    calc finrank F (range S) ≤ finrank F (Fin m → F) := Submodule.finrank_le _
      _ = m := by rw [Module.finrank_pi]; simp
  have hinf0 : finrank F ↥(U ⊓ W) = 0 := by rw [disjoint_iff.mp hdisj]; simp
  have hsup : finrank F ↥(U ⊔ W) = m + finrank F W := by
    have := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hinf0, hfU] at this; omega
  have hsuple : finrank F ↥(U ⊔ W) ≤ finrank F V := Submodule.finrank_le _
  have hsupeq : finrank F ↥(U ⊔ W) = finrank F V := by omega
  have hcodisj : Codisjoint U W := by
    rw [codisjoint_iff]; exact Submodule.eq_top_of_finrank_eq hsupeq
  exact ⟨W, hWinv, ⟨hdisj, hcodisj⟩, by omega⟩

omit [Finite F V] in
/-- Coercion commutes with powers of a restricted operator:
{lit}`↑((T.restrict h) ^ k x) = (T ^ k) ↑x`. -/
theorem coe_restrict_pow {W : Submodule F V} (T : V →ₗ[F] V) (h : ∀ x ∈ W, T x ∈ W) :
    ∀ (k : ℕ) (x : ↥W), (((T.restrict h) ^ k) x : V) = (T ^ k) (x : V) := by
  intro k
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply,
      LinearMap.coe_restrict_apply]

/-- Chains {lit}`v i, T(v i), …, T^{Mᵢ−1}(v i)` with {lit}`T^{Mᵢ}(v i) = 0` that
together form a basis of {lit}`V` (the form of Exercise 9, with {lit}`mᵢ = Mᵢ − 1`). -/
def HasNilpotentChainBasis (T : V →ₗ[F] V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (M : ι → ℕ) (v : ι → V),
    (∀ i, 0 < M i) ∧ (∀ i, (T ^ (M i)) (v i) = 0) ∧
    LinearIndependent F (fun p : Σ i, Fin (M i) => (T ^ (p.2 : ℕ)) (v p.1)) ∧
    Submodule.span F (Set.range (fun p : Σ i, Fin (M i) => (T ^ (p.2 : ℕ)) (v p.1))) = ⊤

set_option maxHeartbeats 800000 in
omit [Finite F V] in
/-- The last step of Axler's proof of 8.45: the chain of {lit}`u` together with
the chains of a {lit}`T`-invariant complement {lit}`W` form a chain basis of
{lit}`V`. -/
theorem jordan_glue (T : V →ₗ[F] V) (m : ℕ) (hm0 : 0 < m) (u : V)
    (hmop : (T ^ m : V →ₗ[F] V) = 0) (hu : (T ^ (m - 1)) u ≠ 0)
    {W : Submodule F V} (hWinv : ∀ x ∈ W, T x ∈ W)
    (hcompl : IsCompl (Submodule.span F (Set.range (fun j : Fin m => (T ^ (j : ℕ)) u))) W)
    {ιW : Type} [Fintype ιW] (MW : ιW → ℕ) (vW : ιW → ↥W)
    (hMWpos : ∀ i, 0 < MW i)
    (hMWkill : ∀ i, ((T.restrict hWinv) ^ (MW i)) (vW i) = 0)
    (hLIW : LinearIndependent F
      (fun p : Σ i, Fin (MW i) => ((T.restrict hWinv) ^ (p.2 : ℕ)) (vW p.1)))
    (hspanW : Submodule.span F (Set.range
      (fun p : Σ i, Fin (MW i) => ((T.restrict hWinv) ^ (p.2 : ℕ)) (vW p.1))) = ⊤) :
    HasNilpotentChainBasis T := by
  set g : Fin m → V := fun j => (T ^ (j : ℕ)) u with hg
  have hgLI : LinearIndependent F g :=
    LADR.Section_8A.exercise_8A_2 T hm0 u hu (by rw [hmop, LinearMap.zero_apply])
  set gU : (Σ _ : Unit, Fin m) → V := fun p => (T ^ (p.2 : ℕ)) u with hgU
  set hWfam : (Σ i : ιW, Fin (MW i)) → V := fun p => (T ^ (p.2 : ℕ)) ↑(vW p.1) with hWf
  set wfam : (Σ i : ιW, Fin (MW i)) → ↥W :=
    fun p => ((T.restrict hWinv) ^ (p.2 : ℕ)) (vW p.1) with hwfam
  have hWfam_eq : hWfam = (W.subtype : ↥W →ₗ[F] V) ∘ wfam := by
    funext p; show (T ^ (p.2 : ℕ)) ↑(vW p.1) = ↑(wfam p)
    rw [hwfam, coe_restrict_pow T hWinv]
  have hspanhW : Submodule.span F (Set.range hWfam) = W := by
    rw [hWfam_eq, Set.range_comp, Submodule.span_image, hspanW, Submodule.map_top,
      Submodule.range_subtype]
  have hrangeU : Set.range gU = Set.range g := by
    ext x; constructor
    · rintro ⟨p, rfl⟩; exact ⟨p.2, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨⟨(), j⟩, rfl⟩
  have hLIgU : LinearIndependent F gU := by
    show LinearIndependent F (g ∘ (fun p : Σ _ : Unit, Fin m => p.2))
    exact hgLI.comp _ (by rintro ⟨⟨⟩, j⟩ ⟨⟨⟩, k⟩ h; simpa using h)
  have hLIhW : LinearIndependent F hWfam := by
    rw [hWfam_eq]; exact hLIW.map' W.subtype (Submodule.ker_subtype W)
  have hdisjspan : Disjoint (Submodule.span F (Set.range gU))
      (Submodule.span F (Set.range hWfam)) := by
    rw [hrangeU, hspanhW]; exact hcompl.disjoint
  set e := Equiv.sumSigmaDistrib
    (fun o : Unit ⊕ ιW => Fin (Sum.elim (fun _ => m) MW o)) with he
  have hFeq : (fun p : Σ o : Unit ⊕ ιW, Fin (Sum.elim (fun _ => m) MW o) =>
      (T ^ (p.2 : ℕ)) (Sum.elim (fun _ => u) (fun i => (vW i : V)) p.1))
      = Sum.elim gU hWfam ∘ e := by
    funext p; obtain ⟨o, j⟩ := p; cases o with
    | inl a => cases a; rfl
    | inr i => rfl
  refine ⟨Unit ⊕ ιW, inferInstance, Sum.elim (fun _ => m) MW,
    Sum.elim (fun _ => u) (fun i => (vW i : V)), ?_, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · exact hm0
    · exact hMWpos i
  · rintro (⟨⟩ | i)
    · show (T ^ m) u = 0; rw [hmop, LinearMap.zero_apply]
    · show (T ^ (MW i)) ↑(vW i) = 0
      rw [← coe_restrict_pow T hWinv (MW i) (vW i), hMWkill i, Submodule.coe_zero]
  · rw [hFeq]
    exact (LinearIndependent.sum_type hLIgU hLIhW hdisjspan).comp e e.injective
  · have hre : Set.range (Sum.elim gU hWfam ∘ ⇑e) = Set.range (Sum.elim gU hWfam) := by
      ext y; simp only [Set.mem_range]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨e x, rfl⟩
      · rintro ⟨z, rfl⟩; obtain ⟨x, rfl⟩ := e.surjective z; exact ⟨x, rfl⟩
    rw [hFeq, hre, Set.Sum.elim_range, Submodule.span_union, hrangeU, hspanhW]
    exact hcompl.sup_eq_top

/-- Axler's proof of 8.45, by induction on {lit}`dim V`: with {lit}`m` minimal
such that {lit}`Tᵐ = 0` and {lit}`Tᵐ⁻¹u ≠ 0`, split off {lit}`span(u, …, Tᵐ⁻¹u)`
({name}`LADR.Section_8C.nilpotent_cyclic_hasCompl`) and apply the induction
hypothesis to the complement. -/
theorem hasNilpotentChainBasis (T : V →ₗ[F] V) (hT : IsNilpotent T) :
    HasNilpotentChainBasis T := by
  suffices H : ∀ (n : ℕ), ∀ {V : Type u} [AddCommGroup V] [Module F V] [Finite F V]
      (T : V →ₗ[F] V), finrank F V = n → IsNilpotent T → HasNilpotentChainBasis T by
    exact H (finrank F V) T rfl hT
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro V _ _ _ T hdim hnil
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim,
        ?_, ?_⟩
      · have : IsEmpty (Σ i : Empty, Fin ((Empty.elim : Empty → ℕ) i)) := ⟨fun p => p.1.elim⟩
        exact linearIndependent_empty_type
      · rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
    · classical
      have hex : ∃ k, (T ^ k : V →ₗ[F] V) = 0 := hnil
      set m := Nat.find hex with hm
      have hmop : (T ^ m : V →ₗ[F] V) = 0 := Nat.find_spec hex
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · exfalso
          rw [h, pow_zero] at hmop
          have hall : ∀ x : V, x = 0 := fun x => by
            have := LinearMap.congr_fun hmop x; simpa using this
          have : Subsingleton V := ⟨fun a b => by rw [hall a, hall b]⟩
          rw [show finrank F V = 0 from Module.finrank_zero_iff.mpr this] at hdim; omega
        · exact h
      have hm1 : (T ^ (m - 1) : V →ₗ[F] V) ≠ 0 :=
        Nat.find_min hex (by rw [← hm]; omega)
      obtain ⟨u, hu⟩ : ∃ u, (T ^ (m - 1)) u ≠ 0 := by
        by_contra h; push Not at h; exact hm1 (LinearMap.ext h)
      obtain ⟨W, hWinv, hcompl, hdimW⟩ := nilpotent_cyclic_hasCompl T m hm0 u hmop hu
      have hWlt : finrank F ↥W < n := by rw [← hdim]; omega
      have hTW : IsNilpotent (T.restrict hWinv) := Module.End.isNilpotent.restrict hWinv hnil
      obtain ⟨ιW, instW, MW, vW, hMWpos, hMWkill, hLIW, hspanW⟩ :=
        IH (finrank F ↥W) hWlt (T.restrict hWinv) rfl hTW
      exact jordan_glue T m hm0 u hmop hu hWinv hcompl MW vW hMWpos hMWkill hLIW hspanW

/-- Chains {lit}`v i, (T − γᵢI)(v i), …, (T − γᵢI)^{Mᵢ−1}(v i)` with
{lit}`(T − γᵢI)^{Mᵢ}(v i) = 0` that together form a basis of {lit}`V`. Listing each
chain in reverse gives a Jordan basis
({lit}`exists_isJordanBasis_of_hasChainBasis`). -/
def HasChainBasis (T : V →ₗ[F] V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (M : ι → ℕ) (γ : ι → F) (v : ι → V),
    (∀ i, 0 < M i) ∧ (∀ i, ((T - γ i • 1) ^ (M i)) (v i) = 0) ∧
    LinearIndependent F
      (fun p : Σ i, Fin (M i) => ((T - γ p.1 • 1) ^ (p.2 : ℕ)) (v p.1)) ∧
    Submodule.span F (Set.range
      (fun p : Σ i, Fin (M i) => ((T - γ p.1 • 1) ^ (p.2 : ℕ)) (v p.1))) = ⊤


/-- The Jordan block of size {lit}`d` with eigenvalue {lit}`γ`: {lit}`γ` on the
diagonal, {lit}`1` on the line directly above it, {lit}`0` elsewhere. -/
def jordanBlock (γ : F) (d : ℕ) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun j k => if j = k then γ else if (k : ℕ) = j + 1 then 1 else 0

open Classical in
/-- 8.44 Definition: Jordan basis. The matrix of {lit}`T` with respect to {lit}`b`
is block diagonal with Jordan blocks {lit}`A₁, …, Aₚ`; the basis is indexed by
pairs (block, position in block). -/
def IsJordanBasis {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (b : Module.Basis (Σ i, Fin (d i)) F V) (T : V →ₗ[F] V) : Prop :=
  ∃ γ : ι → F, LinearMap.toMatrix b b T = Matrix.blockDiagonal' fun i => jordanBlock (γ i) (d i)

omit [Finite F V] in
/-- Reading 8.44 column by column: {lit}`b` is a Jordan basis if {lit}`T` maps each
basis vector to {lit}`γ` times itself plus the previous vector of its block. -/
theorem isJordanBasis_of_apply {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (b : Module.Basis (Σ i, Fin (d i)) F V) (T : V →ₗ[F] V) (γ : ι → F)
    (h : ∀ i (j : Fin (d i)), T (b ⟨i, j⟩) =
      γ i • b ⟨i, j⟩ + if hj : 0 < (j : ℕ) then b ⟨i, ⟨j - 1, by omega⟩⟩ else 0) :
    IsJordanBasis b T := by
  classical
  refine ⟨γ, ?_⟩
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [LinearMap.toMatrix_apply, h, Matrix.blockDiagonal'_apply]
  by_cases hii : i = i'
  · subst hii
    simp only [↓reduceDIte, cast_eq, jordanBlock, Matrix.of_apply]
    split_ifs <;>
      simp_all [Module.Basis.repr_self, Finsupp.single_apply, Fin.ext_iff] <;> omega
  · simp only [hii, ↓reduceDIte]
    split_ifs <;> simp [Module.Basis.repr_self, Ne.symm hii]

omit [Finite F V] in
/-- A chain basis, each chain listed in reverse, is a Jordan basis. -/
theorem exists_isJordanBasis_of_hasChainBasis (T : V →ₗ[F] V) (h : HasChainBasis T) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (b : Module.Basis (Σ i, Fin (d i)) F V),
      IsJordanBasis b T := by
  obtain ⟨ι, _, M, γ, v, -, hkill, hLI, hspan⟩ := h
  set B := Module.Basis.mk hLI hspan.ge with hB
  refine ⟨ι, inferInstance, M, B.reindex (Equiv.sigmaCongrRight fun i => Fin.revPerm),
    isJordanBasis_of_apply _ T γ fun i j => ?_⟩
  have hb : ∀ (i : ι) (j : Fin (M i)),
      B.reindex (Equiv.sigmaCongrRight fun i => Fin.revPerm) ⟨i, j⟩ =
        ((T - γ i • 1) ^ (M i - (j + 1))) (v i) := by
    intro i j
    rw [Module.Basis.reindex_apply, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply,
      hB, Module.Basis.mk_apply]
    simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
  have key : T (((T - γ i • 1) ^ (M i - (j + 1))) (v i)) =
      γ i • ((T - γ i • 1) ^ (M i - (j + 1))) (v i) + ((T - γ i • 1) ^ (M i - j)) (v i) := by
    have : M i - j = (M i - (j + 1)) + 1 := by omega
    rw [this, pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply]
    abel
  rw [hb, key]
  congr 1
  split_ifs with hj
  · rw [hb]; congr 2; show M i - (j : ℕ) = M i - ((j : ℕ) - 1 + 1); omega
  · rw [show (j : ℕ) = 0 by omega, Nat.sub_zero, hkill]

/-- 8.45 Every nilpotent operator has a Jordan basis (over any field). -/
theorem exists_isJordanBasis_of_isNilpotent (T : V →ₗ[F] V) (hT : IsNilpotent T) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (b : Module.Basis (Σ i, Fin (d i)) F V),
      IsJordanBasis b T := by
  obtain ⟨ι, _, M, v, hpos, hkill, hLI, hspan⟩ := hasNilpotentChainBasis T hT
  refine exists_isJordanBasis_of_hasChainBasis T
    ⟨ι, inferInstance, M, fun _ => 0, v, hpos, ?_, ?_, ?_⟩ <;>
    simpa only [zero_smul, sub_zero]

set_option maxHeartbeats 800000 in
/-- Axler's proof of 8.46: chains for each nilpotent {lit}`(T − λₖI)|_{G(λₖ,T)}`
(8.22(b), 8.45), put together along the decomposition 8.22(c). -/
theorem hasChainBasis {V : Type u} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) : HasChainBasis T := by
  classical
  have hInt := LADR.Section_8B.isInternal_maxGenEigenspace T
  set A : LADR.Section_8B.eigenvalues T → Submodule ℂ V :=
    fun μ => maxGenEigenspace T μ with hA
  set N : ∀ μ, ↥(A μ) →ₗ[ℂ] ↥(A μ) :=
    fun μ => (LADR.Section_8B.invariantUnder_sub_smul T μ).restrict with hNdef
  have hNnil : ∀ μ, IsNilpotent (N μ) :=
    fun μ => LADR.Section_8B.isNilpotent_restrict_sub_smul T μ
  have hJB : ∀ μ, ∃ (ιμ : Type) (_ : Fintype ιμ) (Mμ : ιμ → ℕ) (vμ : ιμ → ↥(A μ)),
      (∀ i, 0 < Mμ i) ∧ (∀ i, (N μ ^ Mμ i) (vμ i) = 0) ∧
      LinearIndependent ℂ (fun p : Σ i, Fin (Mμ i) => (N μ ^ (p.2 : ℕ)) (vμ p.1)) ∧
      Submodule.span ℂ (Set.range
        (fun p : Σ i, Fin (Mμ i) => (N μ ^ (p.2 : ℕ)) (vμ p.1))) = ⊤ :=
    fun μ => hasNilpotentChainBasis (N μ) (hNnil μ)
  choose ιμ instμ Mμ vμ hposμ hkillμ hLIμ hspanμ using hJB
  have : ∀ μ, Fintype (ιμ μ) := instμ
  set bμ : ∀ μ, Module.Basis (Σ i : ιμ μ, Fin (Mμ μ i)) ℂ ↥(A μ) :=
    fun μ => Module.Basis.mk (hLIμ μ) (hspanμ μ).ge with hbμ
  set B := hInt.collectedBasis bμ with hB
  set e := Equiv.sigmaAssoc
    (fun (μ : LADR.Section_8B.eigenvalues T) (i : ιμ μ) => Fin (Mμ μ i)) with he
  have hbridge : ∀ (μ : LADR.Section_8B.eigenvalues T) (i : ιμ μ) (j : ℕ),
      ((T - (μ : ℂ) • 1) ^ j) (↑(vμ μ i) : V) = ↑((N μ ^ j) (vμ μ i)) := fun μ i j =>
    (LADR.Section_5B.restrict_pow_coe _ j _).symm
  have hFeq : (fun p : Σ a : Σ μ : LADR.Section_8B.eigenvalues T, ιμ μ, Fin (Mμ a.1 a.2) =>
      ((T - (p.1.1 : ℂ) • 1) ^ (p.2 : ℕ)) (↑(vμ p.1.1 p.1.2) : V))
      = ⇑B ∘ e := by
    funext p; obtain ⟨⟨μ, i⟩, j⟩ := p
    rw [hB, DirectSum.IsInternal.collectedBasis_coe]
    show ((T - (μ : ℂ) • 1) ^ (j : ℕ)) (↑(vμ μ i) : V) = ↑(bμ μ ⟨i, j⟩)
    rw [hbμ, Module.Basis.mk_apply, hbridge]
  refine ⟨Σ μ : LADR.Section_8B.eigenvalues T, ιμ μ, inferInstance, fun a => Mμ a.1 a.2,
    fun a => (a.1 : ℂ),
    fun a => (↑(vμ a.1 a.2) : V), ?_, ?_, ?_, ?_⟩
  · rintro ⟨μ, i⟩; exact hposμ μ i
  · rintro ⟨μ, i⟩
    show ((T - (μ : ℂ) • 1) ^ (Mμ μ i)) (↑(vμ μ i) : V) = 0
    rw [hbridge, hkillμ μ i, Submodule.coe_zero]
  · rw [hFeq]; exact B.linearIndependent.comp e e.injective
  · have hre : Set.range (⇑B ∘ ⇑e) = Set.range ⇑B := by
      ext y; simp only [Set.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨e x, rfl⟩
      · rintro ⟨z, rfl⟩; obtain ⟨x, rfl⟩ := e.surjective z; exact ⟨x, rfl⟩
    rw [hFeq, hre, Module.Basis.span_eq]

/-- 8.46 Jordan form: over {lit}`ℂ`, every operator has a Jordan basis. -/
theorem exists_isJordanBasis {V : Type u} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (b : Module.Basis (Σ i, Fin (d i)) ℂ V),
      IsJordanBasis b T :=
  exists_isJordanBasis_of_hasChainBasis T (hasChainBasis T)

end JordanBasis

/-- 8.42 Example: {lit}`T(z₁, z₂, z₃, z₄) = (0, z₁, z₂, z₃)` on {lit}`ℂ⁴`. -/
def T_8_42 : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun v := ![0, v 0, v 1, v 2]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp

/-- 8.42: {lit}`T⁴ = 0`, so {lit}`T` is nilpotent. -/
theorem T_8_42_pow_four : T_8_42 ^ 4 = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;> simp [pow_succ, Module.End.mul_apply, T_8_42]

/-- 8.42: the basis {lit}`T³v, T²v, Tv, v` with {lit}`v = (1, 0, 0, 0)`, a single
block. -/
noncomputable def basis_8_42 : Module.Basis (Σ _ : Fin 1, Fin 4) ℂ (Fin 4 → ℂ) :=
  (Pi.basisFun ℂ (Fin 4)).reindex
    (Equiv.ofBijective (fun p : Σ _ : Fin 1, Fin 4 => p.2.rev) (by decide)).symm

theorem basis_8_42_apply (j : Fin 4) :
    basis_8_42 ⟨0, j⟩ = (T_8_42 ^ (3 - (j : ℕ))) ![1, 0, 0, 0] := by
  funext k
  fin_cases j <;> fin_cases k <;>
    simp [basis_8_42, Module.Basis.reindex_apply, pow_succ, Module.End.mul_apply, T_8_42,
      Fin.rev]

/-- 8.42: the matrix of {lit}`T` with respect to this basis is the {lit}`4`-by-{lit}`4`
Jordan block with {lit}`0` on the diagonal. -/
theorem isJordanBasis_8_42 : IsJordanBasis basis_8_42 T_8_42 := by
  refine isJordanBasis_of_apply _ _ (fun _ => 0) fun i j => ?_
  fin_cases i
  funext k
  fin_cases j <;> fin_cases k <;>
    simp [basis_8_42, Module.Basis.reindex_apply, T_8_42, Fin.rev]

/-- 8.43 Example: {lit}`T(z₁, …, z₆) = (0, z₁, z₂, 0, z₄, 0)` on {lit}`ℂ⁶`. -/
def T_8_43 : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun v := ![0, v 0, v 1, 0, v 3, 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp

/-- 8.43: {lit}`T³ = 0`, so {lit}`T` is nilpotent. -/
theorem T_8_43_pow_three : T_8_43 ^ 3 = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;> simp [pow_succ, Module.End.mul_apply, T_8_43]

/-- 8.43: there is no {lit}`v` with {lit}`T⁵v, T⁴v, …, Tv, v` a basis of {lit}`ℂ⁶`. -/
theorem not_exists_cyclic_basis_8_43 :
    ¬ ∃ v : Fin 6 → ℂ, LinearIndependent ℂ (fun k : Fin 6 => (T_8_43 ^ (k : ℕ)) v) := by
  rintro ⟨v, hv⟩
  apply hv.ne_zero 5
  show (T_8_43 ^ 5) v = 0
  rw [show 5 = 2 + 3 from rfl, pow_add, T_8_43_pow_three, mul_zero, LinearMap.zero_apply]

/-- The positions of {lit}`T²v₁, Tv₁, v₁, Tv₂, v₂, v₃` in {lit}`ℂ⁶` for 8.43. -/
def index_8_43 : (Σ k : Fin 3, Fin (![3, 2, 1] k)) → Fin 6
  | ⟨0, j⟩ => ⟨2 - j, by omega⟩
  | ⟨1, j⟩ => ⟨4 - j, by omega⟩
  | ⟨2, _⟩ => 5

theorem index_8_43_bijective : Function.Bijective index_8_43 := by decide

/-- 8.43: the basis {lit}`T²v₁, Tv₁, v₁, Tv₂, v₂, v₃` with {lit}`v₁ = e₁`,
{lit}`v₂ = e₄`, {lit}`v₃ = e₆`: blocks of sizes {lit}`3`, {lit}`2`, {lit}`1`. -/
noncomputable def basis_8_43 : Module.Basis (Σ k : Fin 3, Fin (![3, 2, 1] k)) ℂ (Fin 6 → ℂ) :=
  (Pi.basisFun ℂ (Fin 6)).reindex (Equiv.ofBijective _ index_8_43_bijective).symm

theorem isJordanBasis_8_43 : IsJordanBasis basis_8_43 T_8_43 := by
  refine isJordanBasis_of_apply _ _ (fun _ => 0) fun i j => ?_
  funext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [basis_8_43, Module.Basis.reindex_apply, T_8_43, index_8_43]

/-! # Exercises -/

/-- 8C.1 {lit}`T(z₁, z₂, z₃) = (z₂, z₃, 0)` on {lit}`ℂ³`. -/
def T_ex_8C_1 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v := ![v 1, v 2, 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp

/-- 8C.1 {lit}`T` does not have a square root. -/
theorem exercise_8C_1 : ¬ ∃ R : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ), IsSquareRoot R T_ex_8C_1 := by
  sorry

/-- 8C.2 {lit}`T(x₁, …, x₅) = (2x₂, 3x₃, −x₄, 4x₅, 0)` on {lit}`F⁵`. -/
def T_ex_8C_2 (F : Type*) [Field F] : (Fin 5 → F) →ₗ[F] (Fin 5 → F) where
  toFun v := ![2 * v 1, 3 * v 2, - v 3, 4 * v 4, 0]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp <;> ring

/-- 8C.2 (a) {lit}`T` is nilpotent. -/
theorem exercise_8C_2a : IsNilpotent (T_ex_8C_2 F) := by
  sorry

/-- 8C.2 (b): the square root of {lit}`I + T` to be found. -/
noncomputable def R_8C_2b (F : Type*) [Field F] : (Fin 5 → F) →ₗ[F] (Fin 5 → F) := sorry

/-- 8C.2 (b) {lit}`R_8C_2b` is a square root of {lit}`I + T` (for {lit}`2 ≠ 0`, as
over {lit}`ℝ` and {lit}`ℂ`). -/
theorem exercise_8C_2b (h2 : (2 : F) ≠ 0) : IsSquareRoot (R_8C_2b F) (1 + T_ex_8C_2 F) := by
  sorry

/-- 8C.3 Over {lit}`ℂ`, every invertible operator has a cube root. -/
theorem exercise_8C_3 {V : Type*} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) (hT : IsUnit T) : ∃ R : V →ₗ[ℂ] V, R ^ 3 = T := by
  sorry

/-- 8C.4 On a real vector space, {lit}`−I` has a square root iff {lit}`dim V` is
even. -/
theorem exercise_8C_4 {V : Type*} [AddCommGroup V] [Module ℝ V] [Finite ℝ V] :
    (∃ R : V →ₗ[ℝ] V, IsSquareRoot R (-1)) ↔ Even (finrank ℝ V) := by
  sorry

/-- 8C.5 {lit}`T(w, z) = (−w − z, 9w + 5z)` on {lit}`ℂ²`. -/
def T_ex_8C_5 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![- v 0 - v 1, 9 * v 0 + 5 * v 1]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp <;> ring

/-- 8C.5: the Jordan basis to be found. -/
noncomputable def jordanBasis_8C_5 : Module.Basis (Σ _ : Fin 1, Fin 2) ℂ (Fin 2 → ℂ) := sorry

/-- 8C.5 {lit}`jordanBasis_8C_5` is a Jordan basis for {lit}`T`. -/
theorem exercise_8C_5 : IsJordanBasis jordanBasis_8C_5 T_ex_8C_5 := by
  sorry

/-- 8C.6: the Jordan basis of {lit}`𝒫₄(ℝ)` to be found. -/
noncomputable def jordanBasis_8C_6 :
    Module.Basis (Σ _ : Fin 1, Fin 5) ℝ (Polynomial.degreeLT ℝ 5) := sorry

/-- 8C.6 {lit}`jordanBasis_8C_6` is a Jordan basis for the differentiation operator
{lit}`Dp = p′` on {lit}`𝒫₄(ℝ)`. -/
theorem exercise_8C_6 (D : Polynomial.degreeLT ℝ 5 →ₗ[ℝ] Polynomial.degreeLT ℝ 5)
    (hD : ∀ p : Polynomial.degreeLT ℝ 5,
      (D p : Polynomial ℝ) = (p : Polynomial ℝ).derivative) :
    IsJordanBasis jordanBasis_8C_6 D := by
  sorry

/-- 8C.7 If {lit}`T` is nilpotent and {lit}`b` is a Jordan basis for {lit}`T`, the
minimal polynomial of {lit}`T` is {lit}`z^{m+1}`, where {lit}`m` is the longest
string of {lit}`1`'s above the diagonal; a block of size {lit}`dᵢ` has
{lit}`dᵢ − 1` of them, so {lit}`m + 1` is the largest block size. -/
theorem exercise_8C_7 [Finite F V] (T : V →ₗ[F] V) (hT : IsNilpotent T) {ι : Type*}
    [Fintype ι] {d : ι → ℕ} (b : Module.Basis (Σ i, Fin (d i)) F V)
    (hb : IsJordanBasis b T) :
    minpoly F T = X ^ (Finset.univ.sup d) := by
  sorry

open Classical in
/-- 8C.8 The matrix of {lit}`T²` with respect to a Jordan basis for {lit}`T`: block
diagonal with blocks {lit}`Aₖ²`, which have {lit}`λₖ²` on the diagonal,
{lit}`2λₖ` directly above it, {lit}`1` on the next line up, and {lit}`0` elsewhere. -/
theorem exercise_8C_8 {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (b : Module.Basis (Σ i, Fin (d i)) F V) (T : V →ₗ[F] V) (γ : ι → F)
    (hb : LinearMap.toMatrix b b T = Matrix.blockDiagonal' fun i => jordanBlock (γ i) (d i)) :
    LinearMap.toMatrix b b (T ^ 2) = Matrix.blockDiagonal' fun i =>
      Matrix.of fun j k : Fin (d i) => if j = k then γ i ^ 2
        else if (k : ℕ) = j + 1 then 2 * γ i else if (k : ℕ) = j + 2 then 1 else 0 := by
  sorry

/-- 8C.9 For nilpotent {lit}`T` there are {lit}`v₁, …, vₙ` and
{lit}`m₁, …, mₙ` with {lit}`T^{mₖ}vₖ, …, Tvₖ, vₖ` together a basis of {lit}`V` and
{lit}`T^{mₖ+1}vₖ = 0` (with {lit}`Mₖ = mₖ + 1`). -/
theorem exercise_8C_9 {V : Type u} [AddCommGroup V] [Module F V] [Finite F V]
    (T : V →ₗ[F] V) (hT : IsNilpotent T) : HasNilpotentChainBasis T :=
  hasNilpotentChainBasis T hT

open Classical in
/-- 8C.10 With respect to a Jordan basis listed in reverse, {lit}`T` has a block
diagonal matrix whose blocks have {lit}`λₖ` on the diagonal, {lit}`1` directly
below it, and {lit}`0` elsewhere. (Reversing the whole list also reverses the order
of the blocks, which the block index {lit}`ι` does not record.) -/
theorem exercise_8C_10 {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (b : Module.Basis (Σ i, Fin (d i)) F V) (T : V →ₗ[F] V) (γ : ι → F)
    (hb : LinearMap.toMatrix b b T = Matrix.blockDiagonal' fun i => jordanBlock (γ i) (d i)) :
    LinearMap.toMatrix (b.reindex (Equiv.sigmaCongrRight fun i => Fin.revPerm))
      (b.reindex (Equiv.sigmaCongrRight fun i => Fin.revPerm)) T =
      Matrix.blockDiagonal' fun i => Matrix.of fun j k : Fin (d i) =>
        if j = k then γ i else if (j : ℕ) = k + 1 then 1 else 0 := by
  sorry

/-- 8C.11 Every vector in a Jordan basis for {lit}`T` is a generalized
eigenvector of {lit}`T`. -/
theorem exercise_8C_11 {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (b : Module.Basis (Σ i, Fin (d i)) F V) (T : V →ₗ[F] V) (hb : IsJordanBasis b T)
    (x : Σ i, Fin (d i)) : ∃ γ, IsGeneralizedEigenvector T γ (b x) := by
  sorry

open Classical in
/-- 8C.12 If {lit}`T` is diagonalizable, {lit}`ℳ(T)` is diagonal with respect to
every Jordan basis for {lit}`T`. -/
theorem exercise_8C_12 [Finite F V] (T : V →ₗ[F] V) (hT : LADR.Section_5D.IsDiagonalizable T)
    {ι : Type*} [Fintype ι] {d : ι → ℕ} (b : Module.Basis (Σ i, Fin (d i)) F V)
    (hb : IsJordanBasis b T) : (LinearMap.toMatrix b b T).IsDiag := by
  sorry

/-- 8C.13 For nilpotent {lit}`T` with chains {lit}`T^{mₖ}vₖ, …, vₖ` forming a basis
and {lit}`T^{mₖ+1}vₖ = 0` (here {lit}`Mₖ = mₖ + 1`), the vectors
{lit}`T^{m₁}v₁, …, T^{mₙ}vₙ` are a basis of {lit}`null T`. -/
theorem exercise_8C_13 [Finite F V] (T : V →ₗ[F] V) (hT : IsNilpotent T) {ι : Type}
    [Fintype ι] (M : ι → ℕ) (v : ι → V) (hM : ∀ i, 0 < M i) (hkill : ∀ i, (T ^ M i) (v i) = 0)
    (hLI : LinearIndependent F (fun p : Σ i, Fin (M i) => (T ^ (p.2 : ℕ)) (v p.1)))
    (hspan : Submodule.span F
      (Set.range fun p : Σ i, Fin (M i) => (T ^ (p.2 : ℕ)) (v p.1)) = ⊤) :
    LinearIndependent F (fun i => (T ^ (M i - 1)) (v i)) ∧
      Submodule.span F (Set.range fun i => (T ^ (M i - 1)) (v i)) = ker T := by
  sorry

/-- 8C.14 Over {lit}`ℂ`, there is no decomposition of {lit}`V` into two nonzero
{lit}`T`-invariant subspaces iff the minimal polynomial of {lit}`T` is
{lit}`(z − γ)^{dim V}` for some {lit}`γ`. -/
theorem exercise_8C_14 {V : Type*} [AddCommGroup V] [Module ℂ V] [Finite ℂ V]
    (T : V →ₗ[ℂ] V) :
    (¬ ∃ U W : Submodule ℂ V, U ≠ ⊥ ∧ W ≠ ⊥ ∧
        InvariantUnder T U ∧ InvariantUnder T W ∧ IsCompl U W) ↔
      ∃ γ : ℂ, minpoly ℂ T = (X - C γ) ^ (finrank ℂ V) := by
  sorry

end LADR.Section_8C
