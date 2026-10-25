/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Data.EReal.Function

@[expose] public section

universe u

variable {E : Type u}

/-- A proper extended-real-valued function never takes the value `-∞` and has nonempty effective
domain. -/
class IsProperExtendedRealFunction (f : E → EReal) : Prop where
  ne_bot : ∀ x, f x ≠ ⊥
  effective_domain_nonempty : (effective_domain f).Nonempty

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
