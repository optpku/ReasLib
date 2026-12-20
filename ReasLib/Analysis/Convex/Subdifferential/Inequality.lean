/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential
public import ReasLib.Analysis.Convex.ProperFunctionOn

/-!
# The subgradient supporting inequality

`SatisfiesSubgradientInequality` expresses affine lower support for an extended-real-valued
function, and `subgradientInequalitySet` collects all algebraic slopes that satisfy it.
This set agrees with the algebraic subdifferential on the effective domain. If the
effective domain is nonempty, the supporting inequality forces the base point to lie in
it, so the two sets agree everywhere. For a proper convex function on a real coordinate
space, a supporting slope forces the value at the base point to be finite.

The zero functional satisfies the supporting inequality exactly at global minimizers.
At the origin, supporting the function with a negative slope is equivalent to making
the origin a global minimizer by adding the corresponding linear functional.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 23.
-/

@[expose] public section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The affine lower-support inequality at `x`, without an effective-domain hypothesis. -/
def SatisfiesSubgradientInequality (f : E → EReal) (x : E) (g : Module.Dual ℝ E) : Prop :=
  ∀ y, f x + (g (y - x) : EReal) ≤ f y

/-- All algebraic slopes satisfying the subgradient inequality at `x`. -/
def subgradientInequalitySet (f : E → EReal) (x : E) : Set (Module.Dual ℝ E) :=
  {g | SatisfiesSubgradientInequality f x g}

/-- Membership in the set of supporting slopes is exactly the affine lower-support
inequality at the base point. -/
theorem mem_subgradientInequalitySet {f : E → EReal} {x : E} {g : Module.Dual ℝ E} :
    g ∈ subgradientInequalitySet f x ↔ SatisfiesSubgradientInequality f x g :=
  Iff.rfl

/-- A point globally minimizes an extended-real-valued function exactly when the zero
functional satisfies the affine lower-support inequality at that point. -/
theorem isMinOn_univ_iff_zero_mem_subgradientInequalitySet (f : E → EReal) (x : E) :
    IsMinOn f Set.univ x ↔ (0 : Module.Dual ℝ E) ∈ subgradientInequalitySet f x := by
  rw [isMinOn_univ_iff, mem_subgradientInequalitySet]
  simp only [SatisfiesSubgradientInequality, LinearMap.zero_apply, EReal.coe_zero, add_zero]

/-- A slope belongs to the subdifferential precisely when it satisfies the inequality
and the base point lies in the effective domain. -/
theorem mem_subdifferential_iff_mem_inequalitySet
    {f : E → EReal} {x : E} {g : Module.Dual ℝ E} :
    g ∈ subdifferential f x ↔ x ∈ effective_domain f ∧ g ∈ subgradientInequalitySet f x :=
  Iff.rfl

/-- At an effective-domain point the inequality-defined set is the subdifferential. -/
theorem subgradientInequalitySet_eq_subdifferential {f : E → EReal} {x : E}
    (hx : x ∈ effective_domain f) : subgradientInequalitySet f x = subdifferential f x := by
  ext g
  exact ⟨fun hg => mem_subdifferential_iff_mem_inequalitySet.mpr ⟨hx, hg⟩,
    fun hg => (mem_subdifferential_iff_mem_inequalitySet.mp hg).2⟩

/-- If the function has a nonempty effective domain, the inequality itself forces the
base point into that domain, so the two sets agree everywhere. -/
theorem subgradientInequalitySet_eq_subdifferential_of_nonempty_domain
    {f : E → EReal} (hf : (effective_domain f).Nonempty) (x : E) :
    subgradientInequalitySet f x = subdifferential f x := by
  ext g
  rw [mem_subdifferential_iff_mem_inequalitySet]
  refine ⟨fun hg => ⟨?_, hg⟩, And.right⟩
  obtain ⟨y, hy⟩ := hf
  refine mem_effective_domain.mpr (lt_top_iff_ne_top.mpr fun hx => ?_)
  have hineq : f x + (g (y - x) : EReal) ≤ f y :=
    (show SatisfiesSubgradientInequality f x g from hg) y
  have hle : ⊤ ≤ f y := by simpa only [hx, EReal.top_add_coe] using hineq
  exact (not_le_of_gt (mem_effective_domain.mp hy)) hle

/-- A negative slope supports `f` at zero precisely when adding the slope to `f`
makes zero a global minimizer. -/
theorem ERealFunction.neg_mem_subgradientInequalitySet_zero_iff
    (f : E → EReal) (g : Module.Dual ℝ E) :
    -g ∈ subgradientInequalitySet f 0 ↔ ∀ u, f 0 ≤ f u + (g u : EReal) := by
  have step (u : E) : f 0 - (g u : EReal) ≤ f u ↔ f 0 ≤ f u + (g u : EReal) :=
    EReal.sub_le_iff_le_add (Or.inl (by simp)) (Or.inl (by simp))
  constructor
  · intro h u
    exact (step u).mp (by
      simpa [sub_eq_add_neg] using (mem_subgradientInequalitySet.mp h) u)
  · intro h
    apply mem_subgradientInequalitySet.mpr
    intro u
    simpa [sub_eq_add_neg] using (step u).mpr (h u)

namespace ERealConvex

/-- A proper convex function has no supporting slopes outside its effective domain. -/
lemma subdiff_eq_empty_off_domain
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) (x : Fin n → ℝ)
    (hx : x ∉ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) :
    subgradientInequalitySet f x = ∅ := by
  rw [effectiveDomain_univ_eq_effective_domain] at hx
  have hdom : (effective_domain f).Nonempty := by
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact properConvexFunctionOn_effectiveDomain_nonempty hproper
  rw [subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hdom]
  exact subdifferential_eq_empty_of_not_mem_effective_domain hx

/-- A proper convex function has a finite value at any point with a supporting slope. -/
lemma finiteAt_of_subdiff_nonempty
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn Set.univ f) (x : Fin n → ℝ)
    (hsub : Set.Nonempty (subgradientInequalitySet f x)) :
    f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal) := by
  have hx : x ∈ effectiveDomain Set.univ f := by
    by_contra h
    have hempty := subdiff_eq_empty_off_domain f hproper x h
    exact Set.not_nonempty_empty (hempty ▸ hsub)
  exact ⟨mem_effectiveDomain_imp_ne_top hx, hproper.2.2 x (Set.mem_univ x)⟩

end ERealConvex
