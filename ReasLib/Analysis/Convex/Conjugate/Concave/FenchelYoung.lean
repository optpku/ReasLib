/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.CoordinateFenchelYoung
public import ReasLib.Analysis.Convex.Conjugate.Concave.Biconjugate

/-!
# The concave Fenchel–Young inequality

For an extended-real function `g` on a finite-dimensional real coordinate space
whose negative is proper convex, the sum of `g y` and its concave conjugate at a
dual vector `uStar` is bounded above by the dot product of `y` and `uStar`.
Equality holds exactly when the linear functional represented by `-uStar`
is a subgradient of `-g` at `y`.
-/

@[expose] public section

namespace ERealConvex

/-- The concave Fenchel–Young equality at a point and a dual coordinate vector. -/
def ConcaveFenchelYoungEqualityAt {m : ℕ}
    (g : (Fin m → ℝ) → EReal) (y uStar : Fin m → ℝ) : Prop :=
  g y + concaveConjugate g uStar = ((dotProduct y uStar : ℝ) : EReal)

/-- The sum of a proper concave function and its concave conjugate is bounded above by the
primal–dual dot product. -/
lemma concaveFenchelYoung_le {m : ℕ}
    (g : (Fin m → ℝ) → EReal)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun y => -g y))
    (y uStar : Fin m → ℝ) :
    g y + concaveConjugate g uStar ≤ ((dotProduct y uStar : ℝ) : EReal) := by
  let h : (Fin m → ℝ) → EReal := fun v => -(g v)
  have hh : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) h := by
    simpa [h] using hg
  have hfy := (fenchelYoung_and_eq_iff_subgradient h hh y (-uStar)).1
  have hfc_ne_bot : fenchelConjugate h (-uStar) ≠ (⊥ : EReal) := by
    exact (proper_fenchelConjugate_of_proper (n := m) (f := h) hh).2.2 (-uStar) (by simp)
  have hneg :
      -(-g y + fenchelConjugate h (-uStar)) ≤
        -(-(((dotProduct y uStar : ℝ) : EReal))) := by
    exact EReal.neg_le_neg_iff.2 (by simpa [h, dotProduct, Finset.sum_neg_distrib] using hfy)
  have hleft :
      -(-g y + fenchelConjugate h (-uStar)) =
        g y + concaveConjugate g uStar := by
    rw [EReal.neg_add (Or.inl (hh.2.2 y (by simp))) (Or.inr hfc_ne_bot)]
    simp [h, concaveConjugate_eq_neg_fenchelConjugate, sub_eq_add_neg]
  simpa [hleft] using hneg

/-- Concave Fenchel–Young equality holds exactly when the negated dual vector represents a
subgradient of the negated function. -/
lemma concaveFenchelYoung_eq_iff_neg_subgradient {m : ℕ}
    (g : (Fin m → ℝ) → EReal)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun y => -g y))
    (y uStar : Fin m → ℝ) :
    ConcaveFenchelYoungEqualityAt g y uStar ↔
      dotProductEquiv ℝ (Fin m) (-uStar) ∈ subgradientInequalitySet (fun v => -(g v)) y := by
  let h : (Fin m → ℝ) → EReal := fun v => -(g v)
  have hh : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) h := by
    -- Apply convex Fenchel–Young to the negated function.
    simpa [h] using hg
  have hFY := fenchelYoung_and_eq_iff_subgradient h hh y (-uStar)
  have hFY' := hFY.2
  have hleft :
      -(-g y + fenchelConjugate h (-uStar)) = g y + concaveConjugate g uStar := by
    rw [concaveConjugate_eq_neg_fenchelConjugate,
      EReal.neg_add (Or.inl (hh.2.2 y (by simp)))
        (Or.inr ((proper_fenchelConjugate_of_proper m hh).2.2 (-uStar) (by simp)))]
    simp [h, sub_eq_add_neg]
  have hpair : ((dotProduct y (-uStar) : ℝ) : EReal) =
      -((dotProduct y uStar : ℝ) : EReal) := by simp
  rw [← hFY', hpair]
  change g y + concaveConjugate g uStar = _ ↔ -g y + fenchelConjugate h (-uStar) = _
  rw [← hleft]
  constructor
  · intro heq
    have := congrArg (fun a : EReal => -a) heq
    simpa only [neg_neg] using this
  · intro heq
    simpa only [neg_neg] using congrArg (fun a : EReal => -a) heq

end ERealConvex
