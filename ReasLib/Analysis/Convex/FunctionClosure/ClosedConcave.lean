/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionClosure.Concave

/-!
# Closed concavity and concave closure

For an extended-real-valued concave function on a real coordinate space that
never takes positive infinity, closed concavity is equivalent to being fixed
by concave closure. Negation reduces the result to convex closure and the
lower semicontinuity of the convex closure of the negated function.
-/

public section

/-- A concave function without positive-infinite values is closed exactly when its
concave closure fixes it. -/
theorem closedConcaveFunction_iff_concaveClosure_eq_self {n : ℕ}
    {g : (Fin n → ℝ) → EReal} (hg : ConcaveFunction g) (htop : ∀ x, g x ≠ ⊤) :
    ClosedConcaveFunction g ↔ concaveClosure g = g := by
  have hNoBot : ∀ x : Fin n → ℝ, -g x ≠ (⊥ : EReal) := by
    simpa using htop
  constructor
  · intro hClosed
    have hClosureEq : convexFunctionClosure (fun x => -g x) = fun x => -g x :=
      convexFunctionClosure_eq_of_closedConvexFunction hClosed hNoBot
    funext x
    change -(convexFunctionClosure (fun z => -g z) x) = g x
    rw [hClosureEq]
    simp
  · intro hClosureEq
    have hNegClosureEq : convexFunctionClosure (fun x => -g x) = fun x => -g x := by
      funext x
      have hPoint := congrFun hClosureEq x
      change -(convexFunctionClosure (fun z => -g z) x) = g x at hPoint
      have hNegPoint := congrArg Neg.neg hPoint
      simpa using hNegPoint
    have hHullLowerSemicontinuous :
        LowerSemicontinuous (lowerSemicontinuousHull (fun x : Fin n → ℝ => -g x)) := by
      exact
        (Classical.choose_spec
          (exists_lowerSemicontinuousHull (fun x : Fin n → ℝ => -g x))).1
    have hClosureLowerSemicontinuous :
        LowerSemicontinuous (convexFunctionClosure (fun x : Fin n → ℝ => -g x)) := by
      simpa [convexFunctionClosure, hNoBot] using hHullLowerSemicontinuous
    exact ⟨hg, hNegClosureEq ▸ hClosureLowerSemicontinuous⟩
