/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.Function
public import Mathlib.Data.Set.Piecewise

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
