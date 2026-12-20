/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.Sublevel
public import ReasLib.Order.Minimizer

/-!
# Global minimizers of extended-real functions

The optimal solution set consists of points attaining the global infimum
at a finite value. It is empty for an improper objective and agrees with
the unconstrained minimizer set for a proper objective. On a finite real
coordinate space, the global minimizers of a convex function form a
convex set because they constitute the sublevel set at the infimum.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 29.
-/

public section

namespace ERealFunction

variable {X : Type*}

/-- The effective domain is nonempty exactly when the infimum of the objective
values is below positive infinity. -/
theorem effectiveDomain_nonempty_iff_sInf_lt_top (f : X → EReal) :
    (effective_domain f).Nonempty ↔ sInf (Set.range f) < ⊤ := by
  rw [sInf_lt_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨f x, ⟨x, rfl⟩, mem_effective_domain.mp hx⟩
  · rintro ⟨_, ⟨x, rfl⟩, hx⟩
    exact ⟨x, mem_effective_domain.mpr hx⟩

/-- The finite-valued global minimizers of an extended-real objective. They lie
in the effective domain, attain the infimum, and have value different from `⊥`. -/
@[expose] def optimalSolutionSet (f : X → EReal) : Set X :=
  {x | x ∈ effective_domain f ∧ f x = sInf (Set.range f) ∧ f x ≠ ⊥}

/-- Membership in the optimal-solution set means feasibility, infimum attainment,
and avoidance of negative infinity. -/
theorem mem_optimalSolutionSet_iff {f : X → EReal} {x : X} :
    x ∈ optimalSolutionSet f ↔
      x ∈ effective_domain f ∧ f x = sInf (Set.range f) ∧ f x ≠ ⊥ :=
  Iff.rfl

/-- An improper extended-real objective has no finite-valued global minimizers. -/
theorem optimalSolutionSet_eq_empty_of_not_proper (f : X → EReal)
    (hf : ¬ IsProperExtendedRealFunction f) : optimalSolutionSet f = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hxDom, hxInf, hxBot⟩ := mem_optimalSolutionSet_iff.mp hx
  apply hf
  refine ⟨fun y hy => hxBot (le_antisymm ?_ bot_le), ⟨x, hxDom⟩⟩
  rw [hxInf, ← hy]
  exact sInf_le ⟨y, rfl⟩

/-- If some objective value is below positive infinity, every global minimizer
lies in the effective domain. -/
theorem unconstrainedSolutions_subset_effectiveDomain (f : X → EReal)
    (hf : (effective_domain f).Nonempty) :
    unconstrained_problem_solutions f ⊆ effective_domain f := by
  obtain ⟨y, hy⟩ := hf
  intro x hx
  exact mem_effective_domain.mpr <|
    lt_of_le_of_lt (mem_unconstrained_problem_solutions_iff_forall_le.mp hx y)
      (mem_effective_domain.mp hy)

/-- The global minimum set of a convex extended-real function on real coordinates
is convex, since it is the sublevel set at the infimum. -/
theorem convex_unconstrainedSolutions {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ConvexFunction f) : Convex ℝ (unconstrained_problem_solutions f) := by
  have hset : unconstrained_problem_solutions f = {x | f x ≤ sInf (Set.range f)} := by
    ext x
    rw [mem_unconstrained_problem_solutions_iff_forall_le, Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact le_sInf (by rintro _ ⟨y, rfl⟩; exact hx y)
    · intro hx y
      exact hx.trans (sInf_le ⟨y, rfl⟩)
  rw [hset]
  exact (convexFunction_level_sets_convex hf (sInf (Set.range f))).2

/-- For a proper extended-real objective, the finite-valued optimal solutions are
exactly the global minimizers. -/
theorem optimalSolutionSet_eq_unconstrained_of_proper (f : X → EReal)
    (hf : IsProperExtendedRealFunction f) :
    optimalSolutionSet f = unconstrained_problem_solutions f := by
  ext x
  rw [mem_optimalSolutionSet_iff, mem_unconstrained_problem_solutions_iff_forall_le]
  constructor
  · intro hx y
    rw [hx.2.1]
    exact sInf_le ⟨y, rfl⟩
  · intro hx
    have hmin : x ∈ unconstrained_problem_solutions f :=
      mem_unconstrained_problem_solutions_iff_forall_le.mpr hx
    refine ⟨unconstrainedSolutions_subset_effectiveDomain f hf.effective_domain_nonempty hmin,
      le_antisymm (le_sInf ?_) (sInf_le ⟨x, rfl⟩), hf.ne_bot x⟩
    rintro _ ⟨y, rfl⟩
    exact hx y

end ERealFunction
