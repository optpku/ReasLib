/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionFunction
public import ReasLib.Analysis.Convex.RecessionCone.Translation
public import ReasLib.Analysis.Convex.Jensen

/-!
# Epigraph of a recession function

For an extended-real function avoiding `-∞` with nonempty effective domain,
the real-height epigraph of its recession function equals the translation
recession cone of its real-height epigraph. A pair consisting of a direction
and a height belongs to this cone precisely when the height bounds all
translated increments in that direction over the effective domain.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 9.
-/

public section

open scoped Pointwise

universe u

namespace ERealFunction

variable {H : Type u} [AddCommGroup H]

/-- A direction `(y, η)` belongs to the translation recession cone of the real-height epigraph
of `f` exactly when `η` bounds every increment `f (x + y) - f x` over the effective domain. -/
theorem mem_translationRecessionCone_realEpigraph_iff
    {f : H → Set.Ioi (⊥ : EReal)} {y : H} {η : ℝ} :
    (y, η) ∈ Set.translationRecessionCone (realEpigraph (fun z : H ↦ (f z : EReal))) ↔
      ∀ x ∈ effectiveDomain f, (f (x + y) : EReal) - (f x : EReal) ≤ η := by
  rw [Set.mem_translationRecessionCone_iff]
  constructor
  · intro hrec x hx
    have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hx)
    have hx_bot : (f x : EReal) ≠ ⊥ := ne_of_gt (f x).2
    -- A finite effective-domain value gives an epigraph point at its real height.
    have hx_epi :
        (x, (f x : EReal).toReal) ∈ realEpigraph (fun z : H ↦ (f z : EReal)) := by
      apply mem_realEpigraph.mpr
      rw [EReal.coe_toReal hx_top hx_bot]
    have htranslate_mem :
        (x + y, (f x : EReal).toReal + η) ∈
          ({(y, η)} : Set (H × ℝ)) + realEpigraph (fun z : H ↦ (f z : EReal)) := by
      exact Set.mem_add.2 ⟨(y, η), by simp, (x, (f x : EReal).toReal), hx_epi, by simp [add_comm]⟩
    have hraw :
        (f (x + y) : EReal) ≤ (((f x : EReal).toReal + η : ℝ) : EReal) :=
      mem_realEpigraph.mp (hrec htranslate_mem)
    -- Cast the translated height back to extended reals and subtract the finite value.
    rw [EReal.coe_add, EReal.coe_toReal hx_top hx_bot,
      add_comm (f x : EReal) (η : EReal)] at hraw
    exact (EReal.sub_le_iff_le_add (.inl hx_bot) (.inl hx_top)).2 hraw
  · intro hinc s hs
    rcases Set.mem_add.1 hs with ⟨p, hp, q, hq, rfl⟩
    have hp' : p = (y, η) := by simpa using hp
    subst p
    rcases q with ⟨x, ξ⟩
    -- The original real height bounds the value and makes the base point effective.
    have hx : x ∈ effectiveDomain f := mem_effective_domain_of_mem_realEpigraph hq
    have hfx_le_ξ : (f x : EReal) ≤ ξ := mem_realEpigraph.mp hq
    have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hx)
    have hx_bot : (f x : EReal) ≠ ⊥ := ne_of_gt (f x).2
    have hxy_le_add : (f (x + y) : EReal) ≤ (η : EReal) + (f x : EReal) :=
      (EReal.sub_le_iff_le_add (.inl hx_bot) (.inl hx_top)).1 (hinc x hx)
    have hxy_le_height : (f (x + y) : EReal) ≤ (η : EReal) + ξ :=
      hxy_le_add.trans (add_le_add_right hfx_le_ξ (η : EReal))
    -- The translated height still dominates the function value.
    change (y + x, η + ξ) ∈ realEpigraph (fun z : H ↦ (f z : EReal))
    apply mem_realEpigraph.mpr
    rw [EReal.coe_add, add_comm y x]
    exact hxy_le_height

/-- For a function with nonempty effective domain, the real-height epigraph of its recession
function equals the translation recession cone of its real-height epigraph. -/
theorem realEpigraph_recession_eq_translationRecessionCone
    (f : H → Set.Ioi (⊥ : EReal)) (hdom : (effectiveDomain f).Nonempty) :
    realEpigraph (fun y : H ↦ (recession f hdom y : EReal)) =
      Set.translationRecessionCone (realEpigraph (fun y : H ↦ (f y : EReal))) := by
  ext ⟨y, η⟩
  -- Both membership conditions say that the real height bounds every translated increment.
  exact mem_realEpigraph.trans
    ((recession_le_iff hdom).trans mem_translationRecessionCone_realEpigraph_iff.symm)

/-- For a `]-∞,+∞]`-valued function that is Jensen convex on its effective domain, the real-height
epigraph of its recession function is the translation recession cone of its real-height epigraph. -/
theorem epigraph_recessionFunction_eq_recessionCone_epigraph
    [Module ℝ H] (f : H → Set.Ioi (⊥ : EReal))
    (hconv : IsConvexOn f (effectiveDomain f)) :
    realEpigraph (fun y : H ↦ (recession f hconv.nonempty y : EReal)) =
      Set.translationRecessionCone (realEpigraph (fun y : H ↦ (f y : EReal))) :=
  realEpigraph_recession_eq_translationRecessionCone f hconv.nonempty

end ERealFunction
