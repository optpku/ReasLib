/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-!
# Real-valued convex conjugacy and affine minorants

The real-valued conjugate on a real inner product space is the conditional
supremum of the inner-product pairing minus the original function.
Lean's real supremum is zero when the range is unbounded above. In coordinate
space, an affine function with a given slope and offset is a minorant
exactly when the corresponding range is bounded above and its supremum
does not exceed the offset subtracted in the affine function.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

@[expose] public section

open scoped InnerProductSpace

universe u

namespace ConvexAnalysis

/-- The real convex conjugate, expressed by the supremum of the inner-product pairing minus
the original function. The real supremum is zero when the range is unbounded above. -/
noncomputable def conjugate {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (x : E) : ℝ :=
  sSup (Set.range (fun z ↦ ⟪x, z⟫_ℝ - f z))

/-- Evaluation of the real convex conjugate as its defining supremum. -/
theorem conjugate_apply {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (x : E) :
    conjugate f x = sSup (Set.range (fun z ↦ ⟪x, z⟫_ℝ - f z)) := by
  -- Unfolding `conjugate` exposes the identical supremum expression.
  rfl

end ConvexAnalysis

open scoped Matrix

/-- Rearranging `x ⬝ᵥ xStar - muStar ≤ f x` yields `x ⬝ᵥ xStar - f x ≤ muStar`. -/
private lemma affine_majorized_iff_forall_dotSub_le_mu {n : Nat} (f : (Fin n → Real) → Real)
    (xStar : Fin n → Real) (muStar : Real) :
    (∀ x : Fin n → Real, x ⬝ᵥ xStar - muStar ≤ f x) ↔
      (∀ x : Fin n → Real, x ⬝ᵥ xStar - f x ≤ muStar) := by
  constructor <;> intro h x <;> have := h x <;> linarith

/-- A pointwise upper bound yields `BddAbove` for the range. -/
private lemma bddAbove_range_of_forall_le {α β : Type*} [Preorder β] (g : α → β) (a : β)
    (h : ∀ x, g x ≤ a) : BddAbove (Set.range g) := by
  refine ⟨a, ?_⟩
  rintro y ⟨x, rfl⟩
  exact h x

/-- The affine function `x ↦ x ⬝ᵥ xStar - muStar` lies below `f` exactly when the
range of `x ↦ x ⬝ᵥ xStar - f x` is bounded above and its supremum is at most `muStar`. -/
theorem affine_majorized_iff_mu_ge_sSup (n : Nat) (f : (Fin n → Real) → Real)
    (xStar : Fin n → Real) (muStar : Real) :
    (∀ x : Fin n → Real, x ⬝ᵥ xStar - muStar ≤ f x) ↔
      BddAbove (Set.range (fun x : Fin n → Real => x ⬝ᵥ xStar - f x)) ∧
        muStar ≥ sSup (Set.range (fun x : Fin n → Real => x ⬝ᵥ xStar - f x)) := by
  classical
  let g : (Fin n → Real) → Real := fun x => x ⬝ᵥ xStar - f x
  have hrearr :
      (∀ x : Fin n → Real, x ⬝ᵥ xStar - muStar ≤ f x) ↔ ∀ x : Fin n → Real, g x ≤ muStar := by
    simpa [g] using (affine_majorized_iff_forall_dotSub_le_mu (f := f) xStar muStar)
  constructor
  · intro h
    have hg : ∀ x : Fin n → Real, g x ≤ muStar := (hrearr.1 h)
    have hb : BddAbove (Set.range g) := bddAbove_range_of_forall_le g muStar hg
    have hsSup : sSup (Set.range g) ≤ muStar := by
      refine csSup_le (s := Set.range g) (a := muStar) (h₁ := Set.range_nonempty g) ?_
      rintro y ⟨x, rfl⟩
      exact hg x
    refine ⟨?_, ?_⟩
    · simpa [g] using hb
    · simpa [ge_iff_le] using hsSup
  · rintro ⟨hb, hmu⟩
    have hsSup : sSup (Set.range g) ≤ muStar := by
      simpa [ge_iff_le] using hmu
    have hg : ∀ x : Fin n → Real, g x ≤ muStar := by
      have hrange : ∀ y ∈ Set.range g, y ≤ muStar :=
        (csSup_le_iff (s := Set.range g) (a := muStar) hb (Set.range_nonempty g)).1 hsSup
      intro x
      exact hrange (g x) ⟨x, rfl⟩
    exact (hrearr.2 hg)
