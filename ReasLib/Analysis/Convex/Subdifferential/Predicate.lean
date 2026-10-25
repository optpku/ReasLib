/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Convex.EffectiveDomain
public import Mathlib.LinearAlgebra.Dual.Defs

@[expose] public section

universe u


section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- A functional `g : Module.Dual ℝ E` is a subgradient of
`f : E → EReal` at `x` when `x` lies in the effective domain of `f` and the
subgradient inequality `f y ≥ f x + g (y - x)` holds for every `y`. -/
def is_subgradient_at (f : E → EReal) (x : E) (g : Module.Dual ℝ E) : Prop :=
  x ∈ effective_domain f ∧ ∀ y : E, f y ≥ f x + (g (y - x) : EReal)

-- Proof sketch: one implication is immediate by restriction. For the converse, if `y` is outside
-- the effective domain then `¬ f y < ⊤`, hence `⊤ ≤ f y`; together with `f y ≤ ⊤` this gives
-- `f y = ⊤`, so the inequality is automatic there.
/-- The subgradient inequality may be checked only on the effective domain, since outside that set
`f y = ⊤` and the inequality is automatic. -/
theorem is_subgradient_at_iff_forall_mem_effective_domain
    (f : E → EReal) (x : E) (g : Module.Dual ℝ E) :
    is_subgradient_at f x g ↔
      x ∈ effective_domain f ∧
        ∀ y ∈ effective_domain f, f y ≥ f x + (g (y - x) : EReal) := by
  constructor
  · rintro ⟨hx, hg⟩
    exact ⟨hx, fun y hy ↦ hg y⟩
  · rintro ⟨hx, hg⟩
    refine ⟨hx, fun y ↦ ?_⟩
    by_cases hy : y ∈ effective_domain f
    · exact hg y hy
    · have hy' : ¬ f y < ⊤ := by
        simpa [effective_domain] using hy
      have hfy_top : f y = ⊤ := le_antisymm le_top (not_lt.mp hy')
      simp [hfy_top]

/-- For a real-valued function, every point lies in the effective domain and the
subgradient predicate reduces to the usual affine lower-support inequality. -/
theorem is_subgradient_at_coe_iff (f : E → ℝ) (x : E) (g : Module.Dual ℝ E) :
    is_subgradient_at (fun y ↦ (f y : EReal)) x g ↔ ∀ y : E, f y ≥ f x + g (y - x) := by
  constructor
  · intro hg y
    have h₀ : (f x : EReal) + (g (y - x) : EReal) ≤ (f y : EReal) := by
      simpa only [ge_iff_le] using hg.2 y
    have h : (((f x + g (y - x) : ℝ) : EReal) ≤ (f y : EReal)) := by
      simpa only [EReal.coe_add] using h₀
    exact EReal.coe_le_coe_iff.mp h
  · intro hg
    refine ⟨by simp [effective_domain], fun y ↦ ?_⟩
    have h₀ : f x + g (y - x) ≤ f y := by
      simpa only [ge_iff_le] using hg y
    have h : (((f x + g (y - x) : ℝ) : EReal) ≤ (f y : EReal)) :=
      EReal.coe_le_coe h₀
    simpa only [ge_iff_le, EReal.coe_add] using h

end
