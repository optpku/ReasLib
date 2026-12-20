/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.WithTopFunction
import Mathlib.Tactic.NormNum

/-!
# Weighted sums on a common effective domain

The restricted weighted sum of two functions with values in `WithTop ℝ`
takes the ordinary real weighted sum where both functions are finite and
positive infinity elsewhere. Its effective domain remains the intersection
even when a weight is zero. With positive weights it agrees with pointwise
addition of the scaled functions. With both weights zero it is the
extended-real indicator of the common domain.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, Chapter 3.
-/

@[expose] public section

universe u

open scoped Pointwise Topology WithTopConvexAnalysis

section

variable {X : Type u} {f : X → WithTop ℝ} {f₁ f₂ : X → WithTop ℝ} {α α₁ α₂ : ℝ}

namespace WithTopConvexAnalysis

/-- The restricted weighted sum agrees with the ordinary weighted real sum on the common
effective domain `dom f₁ ∩ dom f₂` and takes the value `⊤` elsewhere. -/
noncomputable def weightedAdd (α₁ α₂ : ℝ) (f₁ f₂ : X → WithTop ℝ) : X → WithTop ℝ :=
  fenchelPrimalExtension (dom f₁ ∩ dom f₂)
    (fun x ↦ α₁ * withTopRealPart f₁ x + α₂ * withTopRealPart f₂ x)

/-- The restricted weighted sum is finite exactly on the common effective
domain of the two summands. -/
theorem dom_weightedAdd :
    dom (weightedAdd α₁ α₂ f₁ f₂) = dom f₁ ∩ dom f₂ := by
  exact dom_fenchelPrimalExtension

/-- On the common effective domain, the finite real part of
`weightedAdd α₁ α₂ f₁ f₂` is the ordinary weighted real sum of the two finite real parts. -/
lemma realPart_weightedAdd
    (f₁ f₂ : X → WithTop ℝ) {α₁ α₂ : ℝ} {x : X}
    (hx : x ∈ dom f₁ ∩ dom f₂) :
    withTopRealPart (weightedAdd α₁ α₂ f₁ f₂) x =
      α₁ * withTopRealPart f₁ x + α₂ * withTopRealPart f₂ x := by
  have hxWeighted : x ∈ dom (weightedAdd α₁ α₂ f₁ f₂) := by
    rw [dom_weightedAdd]
    exact hx
  -- Compare both sides after coercing back to `WithTop ℝ`, where `weightedAdd` is explicit.
  apply WithTop.coe_injective
  calc
    (((withTopRealPart (weightedAdd α₁ α₂ f₁ f₂) x : ℝ) : WithTop ℝ))
        = weightedAdd α₁ α₂ f₁ f₂ x := by
            rw [coe_withTopRealPart hxWeighted]
    _ = (((α₁ * withTopRealPart f₁ x + α₂ * withTopRealPart f₂ x : ℝ) : WithTop ℝ)) := by
          exact fenchelPrimalExtension_apply_of_mem hx

/-- Multiplying by a strictly positive scalar preserves effective-domain
membership for `WithTop ℝ`-valued functions. -/
lemma mem_dom_smul_iff_of_pos
    (f : X → WithTop ℝ) {α : ℝ} (hα : 0 < α) {x : X} :
    x ∈ dom ((α : WithTop ℝ) • f) ↔ x ∈ dom f := by
  -- A strictly positive scalar keeps `⊤` at `⊤`, so finiteness is unchanged.
  by_cases hx : x ∈ dom f
  · have hx' : x ∈ dom ((α : WithTop ℝ) • f) := by
      rw [mem_withTopEffectiveDomain_iff, Pi.smul_apply, smul_eq_mul,
        ← coe_withTopRealPart hx]
      simpa using
        (show (((α * withTopRealPart f x : ℝ) : WithTop ℝ) < ⊤) from WithTop.coe_lt_top _)
    simp [hx, hx']
  · have hxtop : f x = ⊤ := by
      exact top_unique (le_of_not_gt hx)
    have hx' : x ∉ dom ((α : WithTop ℝ) • f) := by
      simp [Pi.smul_apply, smul_eq_mul, hxtop, hα.ne']
    simp [hx, hx']

/-- Under strictly positive weights, the weighted pointwise sum is
finite exactly where both summands are finite. -/
private lemma weightedAddDom_mem_iff_of_pos
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {x : X} :
    x ∈ dom ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂) ↔
      x ∈ dom f₁ ∧ x ∈ dom f₂ := by
  -- Finite pointwise sums are exactly the points where both scaled summands stay finite.
  rw [mem_withTopEffectiveDomain_iff, Pi.add_apply, WithTop.add_lt_top]
  simpa [mem_withTopEffectiveDomain_iff] using
    (show x ∈ dom ((α₁ : WithTop ℝ) • f₁) ∧ x ∈ dom ((α₂ : WithTop ℝ) • f₂) ↔
        x ∈ dom f₁ ∧ x ∈ dom f₂ from by
      simp [mem_dom_smul_iff_of_pos f₁ hα₁, mem_dom_smul_iff_of_pos f₂ hα₂])

/-- Under strictly positive weights, the weighted sum agrees with the canonical
pointwise weighted sum. -/
theorem weightedAdd_eq_pointwise_of_pos
    (f₁ f₂ : X → WithTop ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    weightedAdd α₁ α₂ f₁ f₂ =
      ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂) := by
  funext x
  by_cases hx : x ∈ dom f₁ ∩ dom f₂
  · rcases hx with ⟨hx₁, hx₂⟩
    have hdom : x ∈ dom f₁ ∩ dom f₂ := ⟨hx₁, hx₂⟩
    -- On the common effective domain, both descriptions reduce to the same real weighted sum.
    calc
      weightedAdd α₁ α₂ f₁ f₂ x
          = (((α₁ * withTopRealPart f₁ x + α₂ * withTopRealPart f₂ x : ℝ) : WithTop ℝ)) := by
              exact fenchelPrimalExtension_apply_of_mem hdom
      _ = (((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂) x) := by
            rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
              ← coe_withTopRealPart hx₁, ← coe_withTopRealPart hx₂]
            exact_mod_cast
              (rfl :
                α₁ * withTopRealPart f₁ x + α₂ * withTopRealPart f₂ x =
                  α₁ * withTopRealPart f₁ x + α₂ * withTopRealPart f₂ x)
  · have hcanon : x ∉ dom ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂) := by
      rw [weightedAddDom_mem_iff_of_pos hα₁ hα₂]
      simpa using hx
    have htop : (((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂) x) = ⊤ := by
      exact top_unique (le_of_not_gt hcanon)
    -- Off the common domain, both functions are forced to `⊤`.
    rw [htop]
    exact fenchelPrimalExtension_apply_of_not_mem hx

end WithTopConvexAnalysis

/-- Under strictly positive weights, the effective domain of the canonical weighted pointwise sum
is exactly the common effective domain of the two summands. -/
theorem withTopEffectiveDomain_nonneg_weighted_add_eq_inter_of_pos
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    dom ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂) =
      dom f₁ ∩ dom f₂ := by
  ext x
  rw [WithTopConvexAnalysis.weightedAddDom_mem_iff_of_pos hα₁ hα₂]
  rfl

/-- The interior of the effective domain of the canonical
weighted pointwise sum equals the intersection of the interiors of the summand domains. -/
theorem interior_effectiveDomain_nonneg_weighted_add_eq_of_pos [TopologicalSpace X]
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    interior (dom ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂)) =
      interior (dom f₁) ∩ interior (dom f₂) := by
  -- Normalize the positive-weight domain first, then use the standard interior-of-intersection rule.
  rw [withTopEffectiveDomain_nonneg_weighted_add_eq_inter_of_pos hα₁ hα₂, interior_inter]

namespace WithTopConvexAnalysis

/-- The weighted sum has interior effective domain
equal to the intersection of the interiors of the two summand domains. -/
theorem interior_dom_weightedAdd [TopologicalSpace X] :
    interior (dom (weightedAdd α₁ α₂ f₁ f₂)) =
      interior (dom f₁) ∩ interior (dom f₂) := by
  -- The weighted sum already has the exact domain intersection built into its definition.
  rw [dom_weightedAdd, interior_inter]

open Classical in
/-- With a positive surviving weight, the zero-left weighted
sum is exactly the `⊤`-extension of the scaled second summand off `dom f₁`. -/
lemma weightedAdd_zero_left
    (f₁ f₂ : X → WithTop ℝ)
    (hα₂ : 0 < α₂) :
    weightedAdd 0 α₂ f₁ f₂ =
      fun y ↦ if y ∈ dom f₁ then ((α₂ : WithTop ℝ) • f₂) y else ⊤ := by
  funext y
  by_cases hy₁ : y ∈ dom f₁
  · by_cases hy₂ : y ∈ dom f₂
    · have hy : y ∈ dom f₁ ∩ dom f₂ := ⟨hy₁, hy₂⟩
      -- On the common domain, both descriptions reduce to the same real scalar multiple.
      rw [weightedAdd, fenchelPrimalExtension_apply_of_mem hy, ite_eq_left hy₁, Pi.smul_apply, smul_eq_mul,
        ← coe_withTopRealPart hy₂, ← WithTop.coe_mul]
      norm_num
    · have hytop : f₂ y = ⊤ := top_unique (le_of_not_gt hy₂)
      -- Off `dom f₂`, positivity keeps the scaled second summand at `⊤`.
      rw [weightedAdd, fenchelPrimalExtension_apply_of_not_mem
        (show y ∉ dom f₁ ∩ dom f₂ from fun hy ↦ hy₂ hy.2), ite_eq_left hy₁]
      simp [hytop, Pi.smul_apply, smul_eq_mul, hα₂.ne']
  · -- Off `dom f₁`, the weighted sum is `⊤` by definition.
    rw [weightedAdd, fenchelPrimalExtension_apply_of_not_mem
      (show y ∉ dom f₁ ∩ dom f₂ from fun hy ↦ hy₁ hy.1), ite_eq_right hy₁]

open Classical in
/-- With a positive surviving weight, the zero-right weighted sum is exactly the `⊤`-extension of the scaled first summand off `dom f₂`. -/
lemma weightedAdd_zero_right
    (f₁ f₂ : X → WithTop ℝ)
    (hα₁ : 0 < α₁) :
    weightedAdd α₁ 0 f₁ f₂ =
      fun y ↦ if y ∈ dom f₂ then ((α₁ : WithTop ℝ) • f₁) y else ⊤ := by
  funext y
  by_cases hy₂ : y ∈ dom f₂
  · by_cases hy₁ : y ∈ dom f₁
    · have hy : y ∈ dom f₁ ∩ dom f₂ := ⟨hy₁, hy₂⟩
      -- On the common domain, both descriptions reduce to the same real scalar multiple.
      rw [weightedAdd, fenchelPrimalExtension_apply_of_mem hy, ite_eq_left hy₂, Pi.smul_apply, smul_eq_mul,
        ← coe_withTopRealPart hy₁, ← WithTop.coe_mul]
      norm_num
    · have hytop : f₁ y = ⊤ := top_unique (le_of_not_gt hy₁)
      -- Off `dom f₁`, positivity keeps the scaled first summand at `⊤`.
      rw [weightedAdd, fenchelPrimalExtension_apply_of_not_mem
        (show y ∉ dom f₁ ∩ dom f₂ from fun hy ↦ hy₁ hy.1), ite_eq_left hy₂]
      simp [hytop, Pi.smul_apply, smul_eq_mul, hα₁.ne']
  · -- Off `dom f₂`, the weighted sum is `⊤` by definition.
    rw [weightedAdd, fenchelPrimalExtension_apply_of_not_mem
      (show y ∉ dom f₁ ∩ dom f₂ from fun hy ↦ hy₂ hy.2), ite_eq_right hy₂]

open Classical in
/-- When both weights vanish, the weighted sum is the
`⊤`-extension of the zero function off the common effective domain. -/
lemma weightedAdd_zero_zero :
    weightedAdd 0 0 f₁ f₂ =
      fun y ↦ if y ∈ dom f₁ ∩ dom f₂ then ((0 : ℝ) : WithTop ℝ) else ⊤ := by
  funext y
  simpa [weightedAdd] using fenchelPrimalExtension_zero_apply (dom f₁ ∩ dom f₂) y

end WithTopConvexAnalysis

end
