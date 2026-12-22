/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Wanli Ma, Yijie Wang, Yuhao Jiang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.EReal.Basic
public import ReasLib.Analysis.Convex.Conjugate.Indicator

/-!
# Unit polars of sets

The one-sided unit polar consists of dual vectors whose pairing with every
point of a set is at most one. For the inner product pairing, a positive
dilation of a set gives the reciprocal dilation of its polar. For the
algebraic evaluation pairing, the unit polar is the unit sublevel of the
Fenchel conjugate of the set indicator. It is an intersection of
half-spaces, is convex, contains the origin, and reverses inclusions.

The pointwise bounds also characterize positive dilates of the algebraic
polar and, under the bipolar identity, positive dilates of the original set.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 7.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 14.
-/

@[expose] public section

universe u

open scoped InnerProductSpace Pointwise

namespace Set

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The one-sided polar of `C` consists of the vectors for which the extended-real supremum
of their inner products with points of `C` is at most one. -/
def innerPolar (C : Set 𝓗) : Set 𝓗 :=
  ofPred fun u : 𝓗 ↦ sSup ((fun x : 𝓗 ↦ (⟪x, u⟫_ℝ : EReal)) '' C) ≤ 1

/-- A vector belongs to the one-sided polar of `C` exactly when its inner product with
each point of `C` is at most one. -/
theorem mem_innerPolar_iff {C : Set 𝓗} {u : 𝓗} :
    u ∈ innerPolar C ↔ ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ 1 := by
  change sSup ((fun x : 𝓗 ↦ (⟪x, u⟫_ℝ : EReal)) '' C) ≤ 1 ↔
    ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ 1
  rw [sSup_le_iff]
  constructor
  · intro hu x hx
    have hxu : (⟪x, u⟫_ℝ : EReal) ≤ (1 : EReal) :=
      hu _ (Set.mem_image_of_mem _ hx)
    rwa [← EReal.coe_one, EReal.coe_le_coe_iff] at hxu
  · intro hu a ha
    rcases ha with ⟨x, hx, rfl⟩
    rw [← EReal.coe_one, EReal.coe_le_coe_iff]
    exact hu x hx

/-- A vector lies in the polar of `γ • C` exactly when its scalar multiple by `γ` lies
in the polar of `C`, since a real scalar can be transferred between the inner product slots. -/
private lemma mem_innerPolar_smul_iff (C : Set 𝓗) (γ : ℝ) {u : 𝓗} :
    u ∈ innerPolar (γ • C) ↔ γ • u ∈ innerPolar C := by
  rw [mem_innerPolar_iff, mem_innerPolar_iff]
  constructor
  · intro hu x hx
    have hsmul : γ • x ∈ γ • C := Set.smul_mem_smul_set hx
    simpa [real_inner_smul_left, real_inner_smul_right, mul_comm] using hu (γ • x) hsmul
  · intro hu y hy
    rcases Set.mem_smul_set.mp hy with ⟨x, hx, rfl⟩
    simpa [real_inner_smul_left, real_inner_smul_right, mul_comm] using hu x hx

/-- For a positive real scalar `γ`, the one-sided polar of `γ • C` is the dilation
of the polar of `C` by the reciprocal scalar `γ⁻¹`. -/
theorem innerPolar_smul_eq_inv_smul
    (C : Set 𝓗) {γ : ℝ} (hγ : 0 < γ) :
    innerPolar (γ • C) = γ⁻¹ • innerPolar C := by
  ext u
  rw [Set.mem_inv_smul_set_iff₀ (ne_of_gt hγ)]
  exact mem_innerPolar_smul_iff C γ

end Set

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The algebraic unit polar of `C` is the sublevel at one of the Fenchel conjugate
of its extended indicator under evaluation. -/
noncomputable def polar (C : Set E) : Set (Module.Dual ℝ E) :=
  {φ : Module.Dual ℝ E |
    fenchelConjugateBilin (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)) (extendedIndicator C) φ ≤
      (1 : EReal)}

/-- An algebraic functional belongs to the polar of `C` iff its value at each point
of `C` is at most one. -/
theorem mem_polar_iff {C : Set E} {φ : Module.Dual ℝ E} :
    φ ∈ polar (E := E) C ↔ ∀ x ∈ C, φ x ≤ 1 := by
  change fenchelConjugateBilin _ (extendedIndicator C) φ ≤ (1 : EReal) ↔ _
  rw [fenchelConjugateBilin_indicator_apply, sSup_le_iff]
  constructor
  · intro h x hx
    have hxle := h _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp (show (φ x : EReal) ≤ ((1 : ℝ) : EReal) from hxle)
  · rintro h _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe (h x hx)

/-- If `C₁ ⊆ C₂`, then the algebraic unit polar of `C₂` is contained in that of `C₁`. -/
theorem polar_antitone_of_subset {C₁ C₂ : Set E}
    (hC : C₁ ⊆ C₂) :
    polar (E := E) C₂ ⊆ polar (E := E) C₁ := by
  intro φ hφ
  have hφ' : ∀ x ∈ C₂, φ x ≤ 1 :=
    (mem_polar_iff (E := E) (C := C₂) (φ := φ)).1 hφ
  refine (mem_polar_iff (E := E) (C := C₁) (φ := φ)).2 ?_
  intro x hx
  exact hφ' x (hC hx)

/-- The polar of any set is convex (as a subset of the dual). -/
theorem convex_polar (C : Set E) : Convex ℝ (polar (E := E) C) := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab
  refine (mem_polar_iff (E := E) (C := C) (φ := a • φ₁ + b • φ₂)).2 ?_
  intro x hx
  have h₁ := (mem_polar_iff (E := E) (C := C) (φ := φ₁)).1 hφ₁ x hx
  have h₂ := (mem_polar_iff (E := E) (C := C) (φ := φ₂)).1 hφ₂ x hx
  calc
    (a • φ₁ + b • φ₂) x = a * φ₁ x + b * φ₂ x := by
      simp [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    _ ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
    _ = 1 := by simpa only [mul_one] using hab

/-- Polar sets are intersections of half-spaces `{φ | φ x ≤ 1}`. -/
lemma polar_eq_iInter_halfspaces (C : Set E) :
    polar (E := E) C = ⋂ x : E, ⋂ (_ : x ∈ C), {φ : Module.Dual ℝ E | φ x ≤ 1} := by
  classical
  ext φ
  constructor
  · intro hφ
    refine Set.mem_iInter.2 (fun x => Set.mem_iInter.2 (fun hx => ?_))
    exact (mem_polar_iff (E := E) (C := C) (φ := φ)).1 hφ x hx
  · intro hφ
    refine (mem_polar_iff (E := E) (C := C) (φ := φ)).2 ?_
    intro x hx
    exact (Set.mem_iInter.1 (Set.mem_iInter.1 hφ x) hx)

/-- The algebraic polar of any set is convex and contains zero. -/
theorem convex_polar_and_zero_mem (C : Set E) :
    Convex ℝ (polar C) ∧ (0 : Module.Dual ℝ E) ∈ polar C := by
  refine ⟨convex_polar C, mem_polar_iff.2 ?_⟩
  intro x hx
  simp

/-- If `C` satisfies the bipolar identity, then `x ∈ r • C` is equivalent to `φ x ≤ r` for all
`φ ∈ polar C` (for `r > 0`). -/
lemma mem_smul_iff_forall_polar_le
    {C : Set E} (hCpolar : {x : E | ∀ φ ∈ polar (E := E) C, φ x ≤ 1} = C) {r : ℝ} (hr : 0 < r)
    {x : E} :
    x ∈ r • C ↔ ∀ φ ∈ polar (E := E) C, φ x ≤ r := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  -- Move membership to `(1/r) • x ∈ C`.
  have hxC : x ∈ r • C ↔ (1 / r) • x ∈ C :=
    by simpa only [one_div] using
      (Set.mem_smul_set_iff_inv_smul_mem₀ hr0 C x : x ∈ r • C ↔ r⁻¹ • x ∈ C)
  -- Unfold the bipolar set equality at `(1/r) • x`.
  have hbip :
      (1 / r) • x ∈ C ↔ ∀ φ ∈ polar (E := E) C, φ ((1 / r) • x) ≤ 1 := by
    constructor
    · intro hxC
      have : (1 / r) • x ∈ {x : E | ∀ φ ∈ polar (E := E) C, φ x ≤ 1} := by
        simpa [hCpolar] using hxC
      simpa [Set.mem_ofPred_eq] using this
    · intro hxP
      have : (1 / r) • x ∈ {x : E | ∀ φ ∈ polar (E := E) C, φ x ≤ 1} := by
        simpa [Set.mem_ofPred_eq] using hxP
      simpa [hCpolar] using this
  -- Convert `φ ((1/r) • x) ≤ 1` to `φ x ≤ r`.
  constructor
  · intro hx
    have hx' : (1 / r) • x ∈ C := (hxC.1 hx)
    have hall : ∀ φ ∈ polar (E := E) C, φ ((1 / r) • x) ≤ 1 := (hbip.1 hx')
    intro φ hφ
    have hdiv : (φ x) / r ≤ 1 := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, smul_eq_mul] using
        (hall φ hφ)
    have : φ x ≤ 1 * r := (_root_.div_le_iff₀ hr).1 hdiv
    simpa [one_mul] using this
  · intro hall
    have hall' : ∀ φ ∈ polar (E := E) C, φ ((1 / r) • x) ≤ 1 := by
      intro φ hφ
      have hdiv : (φ x) / r ≤ 1 := by
        have : φ x ≤ (1 : ℝ) * r := by simpa [one_mul] using hall φ hφ
        have : (φ x) / r ≤ (1 : ℝ) := (_root_.div_le_iff₀ hr).2 this
        simpa using this
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, smul_eq_mul] using hdiv
    have hx' : (1 / r) • x ∈ C := (hbip.2 hall')
    exact (hxC.2 hx')

/-- Membership in `r • polar C` is equivalent to a uniform bound `φ x ≤ r` on `C` (for `r > 0`). -/
lemma mem_smul_polar_iff_forall_le (C : Set E) {r : ℝ} (hr : 0 < r)
    {φ : Module.Dual ℝ E} :
    φ ∈ r • polar (E := E) C ↔ ∀ x ∈ C, φ x ≤ r := by
  constructor
  · rintro ⟨ψ, hψ, rfl⟩ x hx
    have hψx : ψ x ≤ 1 := (mem_polar_iff (E := E) (C := C) (φ := ψ)).1 hψ x hx
    have hmul : r * ψ x ≤ r * (1 : ℝ) :=
      mul_le_mul_of_nonneg_left hψx (le_of_lt hr)
    simpa [smul_eq_mul, mul_assoc, mul_one] using hmul
  · intro h
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hpol : (1 / r) • φ ∈ polar (E := E) C := by
      refine (mem_polar_iff (E := E) (C := C) (φ := (1 / r) • φ)).2 ?_
      intro x hx
      have hx' : φ x ≤ r := h x hx
      have : (φ x) / r ≤ 1 := by
        have : φ x ≤ (1 : ℝ) * r := by simpa [one_mul] using hx'
        have : (φ x) / r ≤ (1 : ℝ) := (_root_.div_le_iff₀ hr).2 this
        simpa using this
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, smul_eq_mul] using this
    refine ⟨(1 / r) • φ, hpol, ?_⟩
    simp [smul_smul, div_eq_mul_inv, hr0]

end
