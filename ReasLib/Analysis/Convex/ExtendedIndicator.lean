/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.Analysis.Convex.EffectiveDomain

@[expose] public section

universe u

variable {α : Type u}

/-- The extended-real-valued indicator function of a set, equal to `0` on the set and `⊤`
outside it. -/
noncomputable def extendedIndicator (C : Set α) : α → EReal :=
  open scoped Classical in
  Set.indicator Cᶜ (fun _ ↦ (⊤ : EReal))

@[inherit_doc] notation "δ_ " C:arg => extendedIndicator C

/-- The extended indicator vanishes at every point of the set. -/
@[simp] theorem extendedIndicator_of_mem {C : Set α} {x : α} (hx : x ∈ C) :
    (δ_ C) x = 0 := by
  simp [extendedIndicator, hx]

/-- The extended indicator is positive infinity at every point outside the set. -/
@[simp] theorem extendedIndicator_of_not_mem {C : Set α} {x : α} (hx : x ∉ C) :
    (δ_ C) x = ⊤ := by
  simp [extendedIndicator, hx]

/-- `δ_C` is the standard indicator of `Cᶜ` with value `⊤`. -/
theorem extendedIndicator_eq_indicator_compl (C : Set α) :
    δ_ C = Set.indicator Cᶜ (fun _ ↦ (⊤ : EReal)) :=
  rfl

/-- The effective domain of the indicator function `δ_C` is exactly the set `C`. -/
@[simp] theorem effective_domain_extendedIndicator (C : Set α) :
    effective_domain (δ_ C) = C := by
  ext x
  by_cases hx : x ∈ C <;> simp [effective_domain, extendedIndicator, hx]

/-- A point belongs to the effective domain of the extended indicator exactly when it belongs
to the underlying set. -/
@[simp] theorem mem_effective_domain_extendedIndicator {C : Set α} {x : α} :
    x ∈ effective_domain (δ_ C) ↔ x ∈ C := by
  simp [effective_domain_extendedIndicator]

/-- The set of points above the extended indicator at real heights is the product of the
underlying set and the nonnegative real ray. -/
theorem extendedIndicator_real_epigraph_set_eq (C : Set α) :
    {p : α × ℝ | (δ_ C) p.1 ≤ (p.2 : EReal)} = C ×ˢ Set.Ici (0 : ℝ) := by
  ext p
  by_cases hp : p.1 ∈ C <;> simp [extendedIndicator, hp]

section

variable [TopologicalSpace α]

/-- The set of points above the extended indicator at real heights is closed if and only if
the underlying set is closed. -/
theorem extendedIndicator_isClosed_real_epigraph_iff_isClosed (C : Set α) :
    IsClosed {p : α × ℝ | (δ_ C) p.1 ≤ (p.2 : EReal)} ↔ IsClosed C := by
  rw [extendedIndicator_real_epigraph_set_eq]
  constructor
  · intro h
    have hslice : (fun x : α ↦ (x, (0 : ℝ))) ⁻¹' (C ×ˢ Set.Ici (0 : ℝ)) = C := by
      ext x
      simp
    have hclosed : IsClosed ((fun x : α ↦ (x, (0 : ℝ))) ⁻¹'
        (C ×ˢ Set.Ici (0 : ℝ))) :=
      h.preimage (continuous_id.prodMk continuous_const)
    simpa only [hslice] using hclosed
  · intro hC
    exact hC.prod isClosed_Ici

/-- The indicator function `δ_C` is closed, equivalently lower
semicontinuous, if and only if the underlying set `C` is closed. -/
theorem extendedIndicator_lowerSemicontinuous_iff_isClosed (C : Set α) :
    LowerSemicontinuous (δ_ C) ↔ IsClosed C := by
  constructor
  · intro h
    have hslice :
        (fun x : α ↦ (x, (0 : EReal))) ⁻¹'
            {p : α × EReal | (δ_ C) p.1 ≤ p.2} = C := by
      ext x
      by_cases hx : x ∈ C <;> simp [extendedIndicator, hx]
    have hclosed :
        IsClosed ((fun x : α ↦ (x, (0 : EReal))) ⁻¹'
          {p : α × EReal | (δ_ C) p.1 ≤ p.2}) :=
      h.isClosed_epigraph.preimage (by continuity)
    simpa [hslice] using hclosed
  · intro hC
    have hopen : IsOpen Cᶜ := hC.isOpen_compl
    simpa [extendedIndicator_eq_indicator_compl] using
      hopen.lowerSemicontinuous_indicator (by simp)

/-- A closed set has a lower semicontinuous extended indicator function. -/
theorem IsClosed.lowerSemicontinuous_extendedIndicator {C : Set α} (hC : IsClosed C) :
    LowerSemicontinuous (δ_ C) :=
  (extendedIndicator_lowerSemicontinuous_iff_isClosed C).2 hC

end
