/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Order.Minimizer
public import ReasLib.Analysis.Convex.Function
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Order.Filter.Extr

/-!
# Extended-real objectives for constrained minimization

The constrained objective agrees with the original function on the feasible set
and takes the value `⊤` outside it. When the function avoids `⊥` off the feasible
set, this construction agrees with adding the extended indicator.

The module identifies the effective domain and real epigraph of the resulting
function and proves convexity for a convex function and feasible set. If the
feasible set meets the effective domain, the global minimizers of the extension
are precisely the feasible minimizers of the original objective.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 3.
-/

@[expose] public section

open Set

universe u

noncomputable section

section

variable {E : Type u}

/-- The constrained objective agrees with `f` on `C` and takes the value `⊤` outside `C`. -/
def constrained_problem_objective (f : E → EReal) (C : Set E) : E → EReal :=
  open scoped Classical in
  C.piecewise f fun _ ↦ (⊤ : EReal)

/-- If `f` never takes the value `⊥` outside `C`, then the constrained objective is `f + δ_C`. -/
theorem constrained_problem_objective_eq_add_extendedIndicator
    (f : E → EReal) (C : Set E) (h_ne_bot : ∀ x ∉ C, f x ≠ ⊥) :
    constrained_problem_objective f C = f + extendedIndicator C := by
  ext x
  by_cases hx : x ∈ C
  · simp [constrained_problem_objective, extendedIndicator, hx]
  · simp [constrained_problem_objective, extendedIndicator, hx,
      EReal.add_top_of_ne_bot (h_ne_bot x hx)]

/-- On the feasible set, the constrained problem objective agrees with the original objective. -/
@[simp] theorem constrained_problem_objective_of_mem
    (f : E → EReal) {C : Set E} {x : E} (hx : x ∈ C) :
    constrained_problem_objective f C x = f x := by
  simp [constrained_problem_objective, hx]

/-- Outside the feasible set, the constrained problem objective takes the value `⊤`. -/
@[simp] theorem constrained_problem_objective_of_not_mem
    (f : E → EReal) {C : Set E} {x : E} (hx : x ∉ C) :
    constrained_problem_objective f C x = ⊤ := by
  simp [constrained_problem_objective, hx]

/-- If the feasible set meets the effective domain, global minimizers of the constrained
objective are exactly the feasible minimizers of the original objective. -/
theorem isMinOn_constrained_problem_objective_iff
    {f : E → EReal} {C : Set E} {x : E} (hC_dom : (C ∩ effective_domain f).Nonempty) :
    IsMinOn (constrained_problem_objective f C) Set.univ x ↔ x ∈ C ∧ IsMinOn f C x := by
  rcases hC_dom with ⟨z, hzC, hz_dom⟩
  rw [isMinOn_univ_iff, isMinOn_iff]
  constructor
  · intro hx
    have hx_le_z : constrained_problem_objective f C x ≤ constrained_problem_objective f C z := hx z
    have hxC : x ∈ C := by
      by_contra hxC
      have hx_top : constrained_problem_objective f C x = ⊤ := by
        simp [constrained_problem_objective, hxC]
      have hz_lt_top : constrained_problem_objective f C z < ⊤ := by
        simpa [constrained_problem_objective, hzC] using hz_dom
      exact (not_le_of_gt hz_lt_top) (hx_top ▸ hx_le_z)
    refine ⟨hxC, ?_⟩
    intro y hyC
    simpa [constrained_problem_objective, hxC, hyC] using hx y
  · rintro ⟨hxC, hx⟩ y
    by_cases hyC : y ∈ C
    · simpa [constrained_problem_objective, hxC, hyC] using hx y hyC
    · simp [constrained_problem_objective, hxC, hyC]

/-- If the feasible set meets the effective domain and the objective avoids `⊥` outside it,
global minimizers of the objective plus its extended indicator are exactly feasible minimizers. -/
theorem isMinOn_add_extendedIndicator_iff
    {f : E → EReal} {C : Set E} {x : E} (hC_dom : (C ∩ effective_domain f).Nonempty)
    (h_ne_bot : ∀ y ∉ C, f y ≠ ⊥) :
    IsMinOn (f + extendedIndicator C) Set.univ x ↔ x ∈ C ∧ IsMinOn f C x := by
  rw [← constrained_problem_objective_eq_add_extendedIndicator f C h_ne_bot]
  exact isMinOn_constrained_problem_objective_iff hC_dom

/-- A point lies in the effective domain of the constrained objective exactly when it is feasible
and the original objective is strictly below `⊤` there. -/
@[simp] theorem mem_effective_domain_constrained_problem_objective
    (f : E → EReal) (C : Set E) (x : E) :
    x ∈ effective_domain (constrained_problem_objective f C) ↔
      x ∈ C ∧ x ∈ effective_domain f := by
  by_cases hx : x ∈ C
  · simp [effective_domain, constrained_problem_objective, hx]
  · simp [effective_domain, constrained_problem_objective, hx]

/-- The effective domain of the constrained objective is the feasible set intersected with the
effective domain of the original objective. -/
theorem effective_domain_constrained_problem_objective
    (f : E → EReal) (C : Set E) :
    effective_domain (constrained_problem_objective f C) = C ∩ effective_domain f := by
  ext x
  simpa using mem_effective_domain_constrained_problem_objective f C x

/-- The real epigraph of the constrained objective is the epigraph of `f` restricted to the
feasible set. -/
theorem realEpigraph_constrained_problem_objective
    (f : E → EReal) (C : Set E) :
    {p : E × ℝ | constrained_problem_objective f C p.1 ≤ (p.2 : EReal)} =
      (C ×ˢ (Set.univ : Set ℝ)) ∩ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  ext p
  by_cases hp : p.1 ∈ C <;> simp [constrained_problem_objective, hp]


/-- If the feasible set meets the effective domain, global minimizers of the constrained
objective are exactly the feasible minimizers of the original objective. -/
theorem unconstrained_problem_solutions_constrained_problem_objective_eq
    (f : E → EReal) (C : Set E) (hC_dom : (C ∩ effective_domain f).Nonempty) :
    unconstrained_problem_solutions (constrained_problem_objective f C) =
      constrained_problem_solutions f C := by
  ext x
  rw [mem_unconstrained_problem_solutions_iff, mem_constrained_problem_solutions_iff]
  rw [isMinOn_constrained_problem_objective_iff hC_dom]

/-- Under the standard side condition excluding the value `-∞` off the feasible set, the
objective `f + extendedIndicator C` has exactly the feasible minimizers of `f`. -/
theorem unconstrained_solutions_add_extendedIndicator_eq
    (f : E → EReal) (C : Set E) (hC_dom : (C ∩ effective_domain f).Nonempty)
    (h_ne_bot : ∀ y ∉ C, f y ≠ ⊥) :
    unconstrained_problem_solutions (f + extendedIndicator C) =
      constrained_problem_solutions f C := by
  rw [← constrained_problem_objective_eq_add_extendedIndicator f C h_ne_bot]
  exact unconstrained_problem_solutions_constrained_problem_objective_eq f C hC_dom

/-- Compatibility alias for the extended-indicator solution-set equality. -/
theorem unconstrained_problem_solutions_composite_indicator_eq
    (f : E → EReal) (C : Set E) (hC_dom : (C ∩ effective_domain f).Nonempty)
    (h_ne_bot : ∀ y ∉ C, f y ≠ ⊥) :
    unconstrained_problem_solutions (f + extendedIndicator C) =
      constrained_problem_solutions f C :=
  unconstrained_solutions_add_extendedIndicator_eq f C hC_dom h_ne_bot


end

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/-- If `f` is convex and `C` is convex, then the extended-real objective associated to the
constrained problem is convex. -/
theorem is_convex_function_constrained_problem_objective
    {f : E → EReal} {C : Set E} (hf : is_convex_function f) (hC : Convex ℝ C) :
    is_convex_function (constrained_problem_objective f C) := by
  have hf_epi : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    simpa [is_convex_function] using hf
  have hconstrained_epi : Convex ℝ
      {p : E × ℝ | constrained_problem_objective f C p.1 ≤ (p.2 : EReal)} := by
    simpa [realEpigraph_constrained_problem_objective] using
      (hC.prod convex_univ).inter hf_epi
  simpa [is_convex_function] using hconstrained_epi

end
