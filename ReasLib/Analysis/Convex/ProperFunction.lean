/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Data.EReal.Function

@[expose] public section

universe u v

variable {E : Type u}

/-- A proper extended-real-valued function never takes the value `-∞` and has nonempty effective
domain. -/
class IsProperExtendedRealFunction (f : E → EReal) : Prop where
  ne_bot : ∀ x, f x ≠ ⊥
  effective_domain_nonempty : (effective_domain f).Nonempty

/-- Properness is exactly avoidance of bottom and nonemptiness of the effective domain. -/
theorem isProperExtendedRealFunction_iff (f : E → EReal) :
    IsProperExtendedRealFunction f ↔
      (∀ x, f x ≠ ⊥) ∧ (effective_domain f).Nonempty := by
  constructor
  · intro h
    exact ⟨h.ne_bot, h.effective_domain_nonempty⟩
  · rintro ⟨hbot, hdom⟩
    exact ⟨hbot, hdom⟩

/-- Precomposing a proper extended-real-valued function with `g` preserves properness
when its effective domain meets the range of `g`. -/
theorem IsProperExtendedRealFunction.comp_of_nonempty_inter_range
    {H : Type u} {K : Type v} {f : K → EReal}
    (hf : IsProperExtendedRealFunction f) (g : H → K)
    (hdom : (effective_domain f ∩ Set.range g).Nonempty) :
    IsProperExtendedRealFunction (f ∘ g) := by
  -- Avoidance of bottom is inherited pointwise from `f`.
  refine ⟨fun x ↦ hf.ne_bot (g x), ?_⟩
  rcases hdom with ⟨y, hy_dom, hy_range⟩
  rcases hy_range with ⟨x, rfl⟩
  -- A preimage of the intersection point lies in the effective domain of the composition.
  exact ⟨x, (mem_effective_domain_comp_iff f g x).2 hy_dom⟩

/-- Properness is equivalent to excluding bottom from the function range and having a
nonempty effective domain. -/
theorem isProperExtendedRealFunction_iff_bot_notMem_range (f : E → EReal) :
    IsProperExtendedRealFunction f ↔
      ⊥ ∉ Set.range f ∧ (effective_domain f).Nonempty := by
  rw [isProperExtendedRealFunction_iff]
  constructor
  · rintro ⟨hbot, hdom⟩
    refine ⟨?_, hdom⟩
    rintro ⟨x, hx⟩
    exact hbot x hx
  · rintro ⟨hrange, hdom⟩
    refine ⟨?_, hdom⟩
    intro x hx
    exact hrange ⟨x, hx⟩

namespace Function

section

variable {E : Type u} [Nonempty E]

/-- A real-valued function, viewed in `EReal`, is proper. -/
@[instance] theorem toEReal_isProper (ω : E → ℝ) :
    IsProperExtendedRealFunction ω.toEReal := by
  refine ⟨?_, ?_⟩
  · intro x
    simp [Function.toEReal]
  · let x : E := Classical.choice inferInstance
    exact ⟨x, by simp [effective_domain, Function.toEReal]⟩


end

end Function

/-- The sum of a proper extended-real-valued function and another function is infinite
outside the effective domain of the latter. -/
lemma compositeObjective_eq_top_of_not_memEffectiveDomain {f g : E → EReal}
    (hfproper : IsProperExtendedRealFunction f)
    {y : E} (hy : y ∉ effective_domain g) :
    (fun x ↦ f x + g x) y = ⊤ := by
  have hgy : g y = ⊤ := le_antisymm le_top (le_of_not_gt hy)
  -- Once `g y = ⊤`, properness of `f` rules out the exceptional `⊥ + ⊤` case.
  change f y + g y = ⊤
  rw [hgy]
  simpa using EReal.add_top_of_ne_bot (hfproper.ne_bot y)
