module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Multilinear.TensorProduct
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linter.Style
public import LinearAlgebraDoneRightLean.Section_2A
public import LinearAlgebraDoneRightLean.Section_2B
public import LinearAlgebraDoneRightLean.Section_2C
public import CompanionHelper

/-!
# Axler, *Linear Algebra Done Right* (4e) — Section 9B: Alternating Multilinear Forms
-/

@[expose] public section

namespace LADR.Section_9B

open LADR.Section_2B (IsBasis)
open Module (Finite finrank Dual)
open Equiv (Perm swap)

universe u

variable {F : Type*} [Field F]
  {V : Type*} [AddCommGroup V] [Module F V]

/-! # Multilinear Forms -/

/-! 9.24 Definition: {lit}`Vᵐ`. A list {lit}`v₁, …, vₘ` in {lit}`V` is a function
{lit}`v : Fin m → V`. -/

/-! 9.25 Definition: {lit}`m`-linear form, {lit}`V⁽ᵐ⁾`, multilinear form. In mathlib
this is {name}`MultilinearMap` into {lit}`F`: a function on {lit}`Vᵐ` that is linear
in each slot when the other slots are held fixed. -/

example (m : ℕ) : Type _ := MultilinearMap F (fun _ : Fin m => V) F

/-- {lit}`v ↦ β(u₁, …, uₖ₋₁, v, uₖ₊₁, …, uₘ)` is linear. -/
example {m : ℕ} (β : MultilinearMap F (fun _ : Fin m => V) F) (u : Fin m → V) (k : Fin m) :
    IsLinearMap F fun v => β (Function.update u k v) :=
  ⟨fun v w => β.map_update_add u k v w, fun c v => β.map_update_smul u k c v⟩

example (m : ℕ) : Module F (MultilinearMap F (fun _ : Fin m => V) F) := inferInstance

/-! 9.26 Example: {lit}`m`-linear forms. -/

/-- 9.26, first bullet: {lit}`β(v₁, v₂, v₃, v₄) = α(v₁, v₂) ρ(v₃, v₄)` for
{lit}`α, ρ ∈ V⁽²⁾`. -/
noncomputable def prodBilinear (α ρ : MultilinearMap F (fun _ : Fin 2 => V) F) :
    MultilinearMap F (fun _ : Fin 4 => V) F :=
  ((LinearMap.mul' F F).compMultilinearMap (α.domCoprod ρ)).domDomCongr finSumFinEquiv

@[simp] theorem prodBilinear_apply (α ρ : MultilinearMap F (fun _ : Fin 2 => V) F)
    (v : Fin 4 → V) : prodBilinear α ρ v = α ![v 0, v 1] * ρ ![v 2, v 3] := by
  rw [prodBilinear, MultilinearMap.domDomCongr_apply, LinearMap.compMultilinearMap_apply,
    MultilinearMap.domCoprod_apply, LinearMap.mul'_apply]
  congr 1
  · congr 1; funext i; fin_cases i <;> rfl
  · congr 1; funext i; fin_cases i <;> rfl

/-- 9.26, second bullet: {lit}`β(T₁, …, Tₘ) = tr(T₁ ⋯ Tₘ)` on {lit}`ℒ(V)`. -/
noncomputable def traceForm (m : ℕ) :
    MultilinearMap F (fun _ : Fin m => Module.End F V) F :=
  (LinearMap.trace F V).compMultilinearMap (MultilinearMap.mkPiAlgebraFin F m (Module.End F V))

@[simp] theorem traceForm_apply (m : ℕ) (T : Fin m → Module.End F V) :
    traceForm m T = LinearMap.trace F V (List.ofFn T).prod := by
  simp [traceForm, MultilinearMap.mkPiAlgebraFin_apply]

/-! # Alternating Multilinear Forms -/

/-! 9.27 Definition: alternating forms, {lit}`V⁽ᵐ⁾_alt`. An {lit}`m`-linear form is
alternating if it is {lit}`0` on every list with {lit}`vⱼ = vₖ` for some
{lit}`j ≠ k`. In mathlib this is {name}`AlternatingMap`, written
{lit}`V [⋀^Fin m]→ₗ[F] F`. -/

example {m : ℕ} (α : V [⋀^Fin m]→ₗ[F] F) (v : Fin m → V) {j k : Fin m}
    (h : v j = v k) (hjk : j ≠ k) : α v = 0 :=
  α.map_eq_zero_of_eq v h hjk

/-- {lit}`V⁽ᵐ⁾_alt` is a subspace of {lit}`V⁽ᵐ⁾`: it is a vector space, and its
inclusion into {lit}`V⁽ᵐ⁾` is linear and injective. -/
example (m : ℕ) : ∃ ι : (V [⋀^Fin m]→ₗ[F] F) →ₗ[F] MultilinearMap F (fun _ : Fin m => V) F,
    Function.Injective ι ∧ ∀ α v, ι α v = α v :=
  ⟨AlternatingMap.toMultilinearMapLM, AlternatingMap.coe_multilinearMap_injective,
    fun _ _ => rfl⟩

/-- 9.28 If {lit}`v₁, …, vₘ` is linearly dependent then {lit}`α(v₁, …, vₘ) = 0` for
every alternating {lit}`α`: some {lit}`vₖ` is a linear combination of
{lit}`v₁, …, vₖ₋₁` (2.19), and {lit}`α` is {lit}`0` when {lit}`vₖ` is replaced by any
of those. -/
@[avoiding AlternatingMap.map_linearDependent]
theorem map_eq_zero_of_linearDependent {m : ℕ} (α : V [⋀^Fin m]→ₗ[F] F)
    (v : Fin m → V) (h : ¬ LinearIndependent F v) : α v = 0 := by
  obtain ⟨k, hk, -⟩ := LADR.Section_2A.linearDependence_lemma v h
  have key : ∀ x ∈ Submodule.span F (v '' {i | i < k}), α (Function.update v k x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      have hjk : j ≠ k := ne_of_lt hj
      refine α.map_eq_zero_of_eq _ ?_ hjk
      rw [Function.update_of_ne hjk, Function.update_self]
    | zero => exact α.map_update_zero v k
    | add x y _ _ hx hy => rw [α.map_update_add, hx, hy, add_zero]
    | smul c x _ hx => rw [α.map_update_smul, hx, smul_zero]
  rw [← key _ hk, Function.update_eq_self]

/-- 9.29 If {lit}`m > dim V` then {lit}`0` is the only alternating {lit}`m`-linear form
on {lit}`V`: every list of length {lit}`m` is linearly dependent (2.22). -/
theorem eq_zero_of_finrank_lt [Finite F V] {m : ℕ} (hm : finrank F V < m)
    (α : V [⋀^Fin m]→ₗ[F] F) : α = 0 := by
  ext v
  refine map_eq_zero_of_linearDependent α v fun hli => ?_
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

/-! # Alternating Multilinear Forms and Permutations -/

/-- 9.30 Swapping the vectors in two slots of {lit}`α(v₁, …, vₘ)` multiplies its value
by {lit}`−1`: put {lit}`vⱼ + vₖ` in both slots and expand. -/
@[avoiding AlternatingMap.map_swap, AlternatingMap.map_perm]
theorem map_comp_swap {m : ℕ} (α : V [⋀^Fin m]→ₗ[F] F) (v : Fin m → V)
    {j k : Fin m} (hjk : j ≠ k) : α (v ∘ swap j k) = -α v := by
  -- {lit}`g x y` is the list with {lit}`x` in slot {lit}`j` and {lit}`y` in slot {lit}`k`
  set g : V → V → Fin m → V := fun x y => Function.update (Function.update v j x) k y with hg
  have hself : ∀ x, α (g x x) = 0 := fun x => by
    refine α.map_eq_zero_of_eq _ ?_ hjk
    simp only [hg, Function.update_self, Function.update_of_ne hjk]
  have haddr : ∀ x y z, α (g x (y + z)) = α (g x y) + α (g x z) := fun x y z =>
    α.map_update_add _ k y z
  have haddl : ∀ x y z, α (g (x + y) z) = α (g x z) + α (g y z) := fun x y z => by
    simp only [hg, Function.update_comm hjk]
    exact α.map_update_add _ j x y
  have h1 : g (v j) (v k) = v := by simp only [hg, Function.update_eq_self]
  have h2 : g (v k) (v j) = v ∘ swap j k := by
    show Function.update (Function.update v j (v k)) k (v j) = _
    rw [Equiv.comp_swap_eq_update, Function.update_comm hjk]
  have h := hself (v j + v k)
  rw [haddr, haddl, haddl, hself, hself, h1, h2, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-! 9.31 Definition: permutation, {lit}`perm m`. In mathlib this is
{name}`Equiv.Perm` {lit}`(Fin m)`; the list {lit}`(j₁, …, jₘ)` is the function
{lit}`k ↦ σ k`. -/

/-- {lit}`(2, 3, 4, 5, 1) ∈ perm 5`; with indices starting at {lit}`0` this is
{lit}`(1, 2, 3, 4, 0)`. -/
example : ⇑(finRotate 5) = ![1, 2, 3, 4, 0] := by decide

/-- The pairs {lit}`k < ℓ` such that {lit}`k` appears after {lit}`ℓ` in the list
{lit}`(j₁, …, jₘ)`; the entry {lit}`k` is in position {lit}`σ⁻¹ k`. -/
def inversions {m : ℕ} (σ : Perm (Fin m)) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ σ⁻¹ p.2 < σ⁻¹ p.1

/-- 9.32 Definition: the sign of a permutation is {lit}`(−1)ᴺ`, where {lit}`N` is the
number of {name}`inversions`. mathlib's {name}`Equiv.Perm.sign` (valued in
{lit}`ℤˣ = {1, −1}`) agrees with this. -/
theorem sign_eq_neg_one_pow {m : ℕ} (σ : Perm (Fin m)) :
    Perm.sign σ = (-1) ^ (inversions σ).card := by
  rw [← Perm.sign_inv, Perm.sign_eq_prod_prod_Ioi, ← Finset.prod_const, inversions,
    Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.Ioi k))]
  · refine Finset.prod_congr rfl fun l hl => ?_
    have hkl := Finset.mem_Ioi.mp hl
    have hne : σ⁻¹ k ≠ σ⁻¹ l := fun h => hkl.ne (σ⁻¹.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ite_eq_left h, ite_eq_right fun h' => h.asymm h'.2]
    · rw [ite_eq_right h.asymm, ite_eq_left ⟨hkl, h⟩]
  · intro l _ hl
    simp [show ¬ k < l from fun h => hl (Finset.mem_Ioi.mpr h)]

/-! 9.33 Example: signs. -/

/-- {lit}`(1, …, m)` has sign {lit}`1`. -/
example (m : ℕ) : Perm.sign (1 : Perm (Fin m)) = 1 := Perm.sign_one

/-- {lit}`(2, 1, 3, 4)` has sign {lit}`−1`, its only inversion being {lit}`(1, 2)`. -/
example : inversions (swap (0 : Fin 4) 1) = {(0, 1)} ∧ Perm.sign (swap (0 : Fin 4) 1) = -1 := by
  decide

/-- {lit}`(2, 3, …, m, 1)` has sign {lit}`(−1)ᵐ⁻¹`; here {lit}`m = n + 1`. -/
example (n : ℕ) : Perm.sign (finRotate (n + 1)) = (-1) ^ n :=
  (sign_finRotate (n + 1)).trans (by simp)

/-- 9.34 Swapping two entries in a permutation multiplies its sign by {lit}`−1`. We use
that mathlib's {name}`Equiv.Perm.sign` is multiplicative, in place of Axler's count of
the pairs that change order. -/
theorem sign_mul_swap {m : ℕ} (σ : Perm (Fin m)) {j k : Fin m} (hjk : j ≠ k) :
    Perm.sign (σ * swap j k) = -Perm.sign σ := by
  rw [Perm.sign_mul, Perm.sign_swap hjk, mul_neg_one]

/-- 9.35 {lit}`α(v_{j₁}, …, v_{jₘ}) = (sign(j₁, …, jₘ)) α(v₁, …, vₘ)`: build the
permutation by swaps, each of which changes both sides by a factor of {lit}`−1`
(9.30, 9.34). -/
@[avoiding AlternatingMap.map_perm]
theorem map_comp_perm {m : ℕ} (α : V [⋀^Fin m]→ₗ[F] F) (v : Fin m → V) (σ : Perm (Fin m)) :
    α (v ∘ σ) = Perm.sign σ • α v := by
  induction σ using Perm.swap_induction_on' with
  | one => rw [Perm.sign_one, one_smul, Perm.coe_one, Function.comp_id]
  | mul_swap σ j k hjk ih =>
    rw [Perm.coe_mul, ← Function.comp_assoc, map_comp_swap α _ hjk, ih, sign_mul_swap σ hjk,
      Units.neg_smul]

/-- 9.36 Formula for {lit}`(dim V)`-linear alternating forms. If
{lit}`vₖ = b₁,ₖe₁ + ⋯ + bₙ,ₖeₙ` for each {lit}`k`, then
{lit}`α(v₁, …, vₙ) = α(e₁, …, eₙ) ∑ (sign(j₁, …, jₙ)) b_{j₁,1} ⋯ b_{jₙ,n}`, the sum
running over {lit}`(j₁, …, jₙ) ∈ perm n`. (Axler takes {lit}`e₁, …, eₙ` to be a basis,
which guarantees that such {lit}`bⱼ,ₖ` exist.) -/
@[avoiding AlternatingMap.eq_smul_basis_det, AlternatingMap.map_perm]
theorem alternating_formula {n : ℕ} (α : V [⋀^Fin n]→ₗ[F] F) (e v : Fin n → V)
    (b : Matrix (Fin n) (Fin n) F) (hb : ∀ k, v k = ∑ j, b j k • e j) :
    α v = α e * ∑ σ : Perm (Fin n), Perm.sign σ • ∏ k, b (σ k) k := by
  -- expand every slot, giving a sum over all functions {lit}`k ↦ jₖ`
  have hexp : α v = ∑ r : Fin n → Fin n, (∏ k, b (r k) k) * α (e ∘ r) := by
    rw [show v = fun k => ∑ j, b j k • e j from funext hb, ← AlternatingMap.coe_multilinearMap,
      MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  rw [hexp, Finset.mul_sum]
  symm
  -- only the permutations contribute
  refine Finset.sum_of_injOn (fun σ : Perm (Fin n) => ⇑σ) (DFunLike.coe_injective.injOn)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun r _ hr => ?_) fun σ _ => ?_
  · have hninj : ¬ Function.Injective r := fun hinj =>
      hr ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.mp hinj),
        Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    obtain ⟨j, k, hrjk, hjk⟩ := Function.not_injective_iff.mp hninj
    rw [α.map_eq_zero_of_eq (e ∘ r) (congrArg e hrjk) hjk, mul_zero]
  · rw [map_comp_perm, mul_smul_comm, mul_smul_comm, mul_comm]

/-- 9.38 For {lit}`φ₁, …, φₙ ∈ V'`, the alternating {lit}`n`-linear form
{lit}`α(v₁, …, vₙ) = ∑ (sign(j₁, …, jₙ)) φ_{j₁}(v₁) ⋯ φ_{jₙ}(vₙ)`. It is alternating
because, when {lit}`vⱼ = vₖ`, the terms of two permutations that differ by the swap of
entries {lit}`j` and {lit}`k` cancel. -/
def dualForm {n : ℕ} (φ : Fin n → Dual F V) : V [⋀^Fin n]→ₗ[F] F :=
  { ∑ σ : Perm (Fin n), Perm.sign σ •
      (MultilinearMap.mkPiAlgebra F (Fin n) F).compLinearMap fun k => φ (σ k) with
    map_eq_zero_of_eq' := by
      intro v j k hv hjk
      simp only [MultilinearMap.toFun_eq_coe, sum_apply,
        smul_apply, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebra_apply]
      refine Finset.sum_involution (fun σ _ => σ * swap j k) (fun σ _ => ?_) (fun σ _ _ h => ?_)
        (fun _ _ => Finset.mem_univ _) (fun σ _ => ?_)
      · have : ∏ i, φ ((σ * swap j k) i) (v i) = ∏ i, φ (σ i) (v i) := by
          refine Fintype.prod_equiv (swap j k) _ _ fun i => ?_
          have hvi : v (swap j k i) = v i := by
            rcases eq_or_ne i j with rfl | hij
            · rw [Equiv.swap_apply_left, hv]
            rcases eq_or_ne i k with rfl | hik
            · rw [Equiv.swap_apply_right, hv]
            · rw [Equiv.swap_apply_of_ne_of_ne hij hik]
          rw [Perm.mul_apply, hvi]
        rw [this, sign_mul_swap σ hjk, Units.neg_smul, add_neg_cancel]
      · exact hjk (Equiv.swap_eq_one_iff.mp (mul_eq_left.mp h))
      · rw [mul_assoc, Equiv.swap_mul_self, mul_one] }

theorem dualForm_apply {n : ℕ} (φ : Fin n → Dual F V) (v : Fin n → V) :
    dualForm φ v = ∑ σ : Perm (Fin n), Perm.sign σ • ∏ k, φ (σ k) (v k) := by
  show (∑ σ : Perm (Fin n), Perm.sign σ •
      (MultilinearMap.mkPiAlgebra F (Fin n) F).compLinearMap fun k => φ (σ k)) v = _
  simp only [sum_apply, smul_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]

/-- If {lit}`φⱼ(eₖ)` is {lit}`1` for {lit}`j = k` and {lit}`0` otherwise, then the form
9.38 has {lit}`α(e₁, …, eₙ) = 1`: only the identity permutation contributes. -/
theorem dualForm_apply_self {n : ℕ} (φ : Fin n → Dual F V) (e : Fin n → V)
    (h : ∀ j k, φ j (e k) = if j = k then 1 else 0) : dualForm φ e = 1 := by
  rw [dualForm_apply, Finset.sum_eq_single 1]
  · simp [h]
  · intro σ _ hσ
    obtain ⟨k, hk⟩ : ∃ k, σ k ≠ k := by
      by_contra! hall
      exact hσ (Equiv.ext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [h, ite_eq_right hk]), smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A nonzero alternating {lit}`(dim V)`-linear form exists: 9.38 for the dual basis. -/
theorem exists_alternating_ne_zero [Finite F V] {n : ℕ} (hn : n = finrank F V) :
    ∃ α : V [⋀^Fin n]→ₗ[F] F, α ≠ 0 := by
  subst hn
  let e := Module.finBasis F V
  refine ⟨dualForm e.coord, fun h => one_ne_zero (α := F) ?_⟩
  rw [← dualForm_apply_self e.coord e fun j k => ?_, h, zero_apply]
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- 9.39 Let {lit}`n = dim V` and let {lit}`α` be a nonzero alternating {lit}`n`-linear
form. Then {lit}`α(e₁, …, eₙ) ≠ 0` iff {lit}`e₁, …, eₙ` is linearly independent. If the
list is independent it is a basis (2.38), so {lit}`α(e₁, …, eₙ) = 0` would give
{lit}`α = 0` by 9.36. -/
@[avoiding AlternatingMap.map_basis_ne_zero_iff, AlternatingMap.map_linearDependent]
theorem map_ne_zero_iff_linearIndependent [Finite F V] {n : ℕ} (hn : n = finrank F V)
    (α : V [⋀^Fin n]→ₗ[F] F) (hα : α ≠ 0) (e : Fin n → V) :
    α e ≠ 0 ↔ LinearIndependent F e := by
  refine ⟨fun h => by_contra fun hdep => h (map_eq_zero_of_linearDependent α e hdep),
    fun hli h0 => hα ?_⟩
  have he := LADR.Section_2C.isBasis_of_linearIndependent_of_card_eq e hli hn
  ext v
  rw [alternating_formula α e v (fun j k => he.toModuleBasis.repr (v k) j) fun k => ?_, h0,
    zero_mul, zero_apply]
  conv_lhs => rw [← he.toModuleBasis.sum_repr (v k)]
  simp only [IsBasis.toModuleBasis_apply]

/-- The first part of the proof of 9.37: if {lit}`α ≠ 0`, every alternating
{lit}`(dim V)`-linear form {lit}`α'` is a scalar multiple of {lit}`α`. -/
@[avoiding AlternatingMap.eq_smul_basis_det]
theorem exists_eq_smul [Finite F V] {n : ℕ} (hn : n = finrank F V)
    (α α' : V [⋀^Fin n]→ₗ[F] F) (hα : α ≠ 0) : ∃ c : F, α' = c • α := by
  obtain ⟨e, he0⟩ : ∃ e, α e ≠ 0 := by
    by_contra! h
    exact hα (AlternatingMap.ext h)
  have he := LADR.Section_2C.isBasis_of_linearIndependent_of_card_eq e
    ((map_ne_zero_iff_linearIndependent hn α hα e).mp he0) hn
  refine ⟨α' e / α e, AlternatingMap.ext fun v => ?_⟩
  have hv : ∀ k, v k = ∑ j, he.toModuleBasis.repr (v k) j • e j := fun k => by
    conv_lhs => rw [← he.toModuleBasis.sum_repr (v k)]
    simp only [IsBasis.toModuleBasis_apply]
  rw [smul_apply, smul_eq_mul,
    alternating_formula α' e v (fun j k => he.toModuleBasis.repr (v k) j) hv,
    alternating_formula α e v (fun j k => he.toModuleBasis.repr (v k) j) hv, ← mul_assoc,
    div_mul_cancel₀ _ he0]

/-- 9.37 {lit}`dim V⁽ᵈⁱᵐ ⱽ⁾_alt = 1`. -/
theorem finrank_alternating_eq_one [Finite F V] :
    finrank F (V [⋀^Fin (finrank F V)]→ₗ[F] F) = 1 := by
  obtain ⟨α, hα⟩ := exists_alternating_ne_zero (F := F) (V := V) rfl
  exact finrank_eq_one α hα fun α' =>
    (exists_eq_smul rfl α α' hα).imp fun _ h => h.symm

/-! # Exercises 9B -/

/-- 9B.1 {lit}`dim V⁽ᵐ⁾ = (dim V)ᵐ`. -/
theorem exercise_9B_1 [Finite F V] (m : ℕ) :
    finrank F (MultilinearMap F (fun _ : Fin m => V) F) = finrank F V ^ m := by
  sorry

/-- 9B.2 For {lit}`n ≥ 3` (written {lit}`n + 3` here), the function
{lit}`α(x, y, z) = x₁y₂z₃ − x₂y₁z₃ − x₃y₂z₁ − x₁y₃z₂ + x₃y₁z₂ + x₂y₃z₁` is an
alternating {lit}`3`-linear form on {lit}`Fⁿ`. -/
theorem exercise_9B_2 (n : ℕ) :
    ∃ α : (Fin (n + 3) → F) [⋀^Fin 3]→ₗ[F] F,
      ∀ x y z : Fin (n + 3) → F,
        α ![x, y, z] =
          x 0 * y 1 * z 2 - x 1 * y 0 * z 2 - x 2 * y 1 * z 0
            - x 0 * y 2 * z 1 + x 2 * y 0 * z 1 + x 1 * y 2 * z 0 := by
  sorry

/-- 9B.3 If an {lit}`m`-linear form is {lit}`0` on every list with {lit}`vⱼ = vⱼ₊₁` for
some {lit}`j`, then it is alternating. -/
theorem exercise_9B_3 {m : ℕ} (α : MultilinearMap F (fun _ : Fin m => V) F)
    (h : ∀ (v : Fin m → V) (j k : Fin m), (k : ℕ) = (j : ℕ) + 1 → v j = v k → α v = 0) :
    ∀ (v : Fin m → V) (j k : Fin m), v j = v k → j ≠ k → α v = 0 := by
  sorry

/-- 9B.4 Prove or give a counterexample: if {lit}`α ∈ V⁽⁴⁾_alt`, then
{lit}`{(v₁, v₂, v₃, v₄) ∈ V⁴ : α(v₁, v₂, v₃, v₄) = 0}` is a subspace of {lit}`V⁴`. -/
def exercise_9B_4 (K : Type u) [Field K] :
    Decidable (∀ (E : Type u) [AddCommGroup E] [Module K E] [Finite K E]
      (α : E [⋀^Fin 4]→ₗ[K] K),
      ∃ U : Submodule K (Fin 4 → E), (U : Set (Fin 4 → E)) = {v | α v = 0}) := by
  sorry

/-- 9B.5 For an {lit}`m`-linear form {lit}`β`, the {lit}`m`-linear form
{lit}`α(v₁, …, vₘ) = ∑ (sign(j₁, …, jₘ)) β(v_{j₁}, …, v_{jₘ})` is alternating. -/
@[avoiding MultilinearMap.alternatization]
theorem exercise_9B_5 {m : ℕ} (β : MultilinearMap F (fun _ : Fin m => V) F) :
    ∃ α : V [⋀^Fin m]→ₗ[F] F,
      ∀ v : Fin m → V, α v = ∑ σ : Perm (Fin m), Perm.sign σ • β (v ∘ σ) := by
  sorry

/-- 9B.6 For an {lit}`m`-linear form {lit}`β`, the {lit}`m`-linear form
{lit}`α(v₁, …, vₘ) = ∑ β(v_{j₁}, …, v_{jₘ})` satisfies
{lit}`α(v_{k₁}, …, v_{kₘ}) = α(v₁, …, vₘ)` for all {lit}`(k₁, …, kₘ) ∈ perm m`. -/
theorem exercise_9B_6 {m : ℕ} (β : MultilinearMap F (fun _ : Fin m => V) F) :
    ∃ α : MultilinearMap F (fun _ : Fin m => V) F,
      (∀ v : Fin m → V, α v = ∑ σ : Perm (Fin m), β (v ∘ σ)) ∧
      ∀ (v : Fin m → V) (τ : Perm (Fin m)), α (v ∘ τ) = α v := by
  sorry

/-- 9B.7: the alternating {lit}`2`-linear form on {lit}`ℝ³` to be found. -/
def α_9B_7 : (Fin 3 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ := sorry

/-- 9B.7: the list {lit}`v₁, v₂` in {lit}`ℝ³` to be found. -/
def v_9B_7 : Fin 2 → (Fin 3 → ℝ) := sorry

/-- 9B.7 9.39 can fail without the hypothesis {lit}`n = dim V`. -/
theorem exercise_9B_7 : α_9B_7 ≠ 0 ∧ LinearIndependent ℝ v_9B_7 ∧ α_9B_7 v_9B_7 = 0 := by
  sorry

end LADR.Section_9B
