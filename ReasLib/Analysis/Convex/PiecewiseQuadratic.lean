/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral
public import Mathlib.Analysis.Convex.Function

/-!
# Finite closed convex piecewise-quadratic functions

This module defines real-valued convex functions with closed epigraphs that
agree with quadratic-affine formulas on a finite polyhedral cover of a real
inner product space. On each cell the quadratic part is given by pairing
the image under a continuous linear map with the input, alongside a linear
term and a constant. An equivalence exposes these conditions for use in
consensus ADMM.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ConsensusADMM

/-- A real objective that is convex with closed epigraph and agrees on a finite
polyhedral cover with explicit continuous quadratic-affine formulas. -/
def IsFiniteClosedConvexPiecewiseQuadratic {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧
    IsClosed {p : E × ℝ | f p.1 ≤ p.2} ∧
    ∃ n : ℕ, ∃ cells : Fin n → Set E,
      ∃ q : Fin n → E →L[ℝ] E, ∃ l : Fin n → E, ∃ c : Fin n → ℝ,
        (∀ z, ∃ i, z ∈ cells i) ∧
        ∀ i, Set.IsPolyhedral (cells i) ∧
          ∀ z ∈ cells i, f z = inner ℝ (q i z) z / 2 + inner ℝ (l i) z + c i

/-- The piecewise-quadratic predicate exposes convexity, closed epigraph, and
its finite polyhedral quadratic presentation. -/
theorem finiteClosedConvexPiecewiseQuadratic_iff {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} :
    IsFiniteClosedConvexPiecewiseQuadratic f ↔
      ConvexOn ℝ Set.univ f ∧
        IsClosed {p : E × ℝ | f p.1 ≤ p.2} ∧
        ∃ n : ℕ, ∃ cells : Fin n → Set E,
          ∃ q : Fin n → E →L[ℝ] E, ∃ l : Fin n → E, ∃ c : Fin n → ℝ,
            (∀ z, ∃ i, z ∈ cells i) ∧
            ∀ i, Set.IsPolyhedral (cells i) ∧
              ∀ z ∈ cells i,
                f z = inner ℝ (q i z) z / 2 + inner ℝ (l i) z + c i := by
  -- Unfolding the predicate leaves the displayed presentation on both sides.
  rfl

end ConsensusADMM
