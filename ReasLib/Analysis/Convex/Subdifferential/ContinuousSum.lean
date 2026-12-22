/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Convex.Subdifferential.Within.Defs
public import ReasLib.Analysis.Convex.DirectionalDerivative
public import ReasLib.Analysis.Convex.PartialInfimum
public import ReasLib.Analysis.Convex.NormalCone
public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import ReasLib.Analysis.Convex.Subdifferential.DirectionalDerivative
public import ReasLib.Analysis.Convex.SubdifferentialSum
public import ReasLib.Analysis.Convex.Subdifferential.SupportContinuous

/-!
# Sum rule in the continuous dual

At a point where one of two globally convex real-valued functions is continuous, the
subdifferential of their sum is the Minkowski sum of their subdifferentials in the
continuous dual. The algebraic sum rule gives a decomposition into supporting slopes.
Continuity of the first summand makes its slope continuous, and subtracting that slope
from the original continuous subgradient gives continuity of the second slope.
-/

@[expose] public section

open Set
open scoped Pointwise

/-- A point-continuous convex summand suffices for the continuous-dual sum rule. -/
theorem subdifferentialAt_add_eq_of_continuousAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : E → ℝ} {x : E} (h₁ : ConvexOn ℝ univ f₁)
    (h₂ : ConvexOn ℝ univ f₂) (hc : ContinuousAt f₁ x) :
    subdifferentialAt (f₁+f₂) x = subdifferentialAt f₁ x + subdifferentialAt f₂ x := by
  let F₁ : E → EReal := fun y => f₁ y
  let F₂ : E → EReal := fun y => f₂ y
  have hc₁ : is_convex_function F₁ := Function.toEReal_isConvexFunction h₁
  have hc₂ : is_convex_function F₂ := Function.toEReal_isConvexFunction h₂
  have hx₁ : x ∈ interior (finite_domain F₁) := by simp [finite_domain,effective_domain,F₁]
  have hx₂ : x ∈ interior (finite_domain F₂) := by simp [finite_domain,effective_domain,F₂]
  have heq := subdifferential_add_eq_sum_subdifferential_at_commonInterior F₁ F₂ x hc₁ hc₂ hx₁ hx₂
  ext g
  constructor
  · intro hg
    have hg' : (g : Module.Dual ℝ E) ∈ subdifferential (F₁+F₂) x := by
      simpa only [F₁,F₂,Pi.add_apply,EReal.coe_add] using! hg
    rw [heq,Set.mem_add] at hg'
    obtain ⟨p,hp,q,hq,hpq⟩ := hg'
    have hp' : ∀ y, f₁ x+p (y-x)≤f₁ y :=
      (is_subgradient_at_coe_iff f₁ x p).mp hp
    let p' : StrongDual ℝ E := ⟨p,p.continuous_of_support_at_continuousAt hc hp'⟩
    have hq' : g-p' ∈ subdifferentialAt f₂ x := by
      change (g-p' : StrongDual ℝ E).toLinearMap ∈ subdifferential F₂ x
      have hqeq : (g-p' : StrongDual ℝ E).toLinearMap=q := by
        ext y
        have h := congrArg (fun p : Module.Dual ℝ E => p y) hpq
        change p y+q y=g y at h
        change g y-p y=q y
        linarith
      rw [hqeq]
      exact hq
    exact ⟨p',hp,g-p',hq',by simp⟩
  · rintro ⟨p,hp,q,hq,rfl⟩
    have h := sum_subdifferential_subset_subdifferential_add F₁ F₂ x
      (Set.mem_add.mpr ⟨(p:Module.Dual ℝ E),hp,(q:Module.Dual ℝ E),hq,rfl⟩)
    simpa only [F₁,F₂,Pi.add_apply,EReal.coe_add] using! h
