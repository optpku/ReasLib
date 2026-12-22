/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
-/

module
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.NormalCone
public import ReasLib.Analysis.Convex.Subdifferential
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.Subdifferential.Within.Real

/-!
# Global minimizers and zero subgradients

For an extended-real function with nonempty effective domain, a point is a
global minimizer exactly when its algebraic subdifferential contains zero.
For real-valued functions on real normed spaces, the same equivalence holds
for the continuous-dual subdifferential. The supporting inequality with zero
slope is precisely the global minimum inequality.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- A point minimizes an extended-real-valued function globally exactly when the zero algebraic
subgradient belongs to its subdifferential, provided the effective domain is nonempty. -/
theorem isMinOn_univ_iff_zero_mem_subdifferential
    {f : E → EReal} (hdom : (effective_domain f).Nonempty) {x : E} :
    IsMinOn f Set.univ x ↔ 0 ∈ subdifferential f x := by
  rw [isMinOn_univ_iff, mem_subdifferential, is_subgradient_at]
  constructor
  · intro hx
    rcases hdom with ⟨y, hy⟩
    refine ⟨lt_of_le_of_lt (hx y) hy, ?_⟩
    intro z
    simpa using hx z
  · rintro ⟨_, hx⟩ y
    simpa using hx y

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a real-valued function, global minimization is equivalent to membership of the zero
continuous linear functional in the canonical continuous-dual subdifferential. -/
theorem isMinOn_univ_iff_zero_mem_subdifferentialAt
    {f : E → ℝ} {x : E} :
    IsMinOn f Set.univ x ↔ (0 : StrongDual ℝ E) ∈ subdifferentialAt f x := by
  have hdom : (effective_domain fun y ↦ (f y : EReal)).Nonempty := ⟨x, by simp [effective_domain]⟩
  have hferm :
      IsMinOn (fun y ↦ (f y : EReal)) Set.univ x ↔
        (0 : Module.Dual ℝ E) ∈ subdifferential (fun y ↦ (f y : EReal)) x :=
    isMinOn_univ_iff_zero_mem_subdifferential hdom
  simp [isMinOn_univ_iff, subdifferentialAt, mem_subdifferential,
    is_subgradient_at_coe_iff] at hferm ⊢

end
