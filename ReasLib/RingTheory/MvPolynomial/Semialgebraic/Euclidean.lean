/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Function
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Semialgebraicity in Euclidean coordinates

For subsets of real Euclidean space, semialgebraicity of the coordinate pullback
is equivalent to a finite presentation by polynomial equalities and strict
inequalities evaluated on the underlying tuples.

For a function with values in `WithTop ℝ`, semialgebraicity is expressed through
its finite-valued graph, with the input in the first coordinates and the real
output in the last coordinate.
-/

public section

/-- A subset of real Euclidean space is semialgebraic in its coordinates exactly when it has a
finite presentation by polynomial equalities and strict inequalities evaluated on unwrapped points. -/
theorem Set.isSemialgebraic_euclidean_iff {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    (WithLp.toLp 2 ⁻¹' S).isSemialgebraic ↔
      ∃ pieces tests : ℕ, ∃ eqPoly ltPoly : Fin pieces → Fin tests → MvPolynomial (Fin d) ℝ,
        ∀ point : EuclideanSpace ℝ (Fin d), point ∈ S ↔ ∃ piece, ∀ test,
          MvPolynomial.eval (WithLp.ofLp point) (eqPoly piece test) = 0 ∧
            MvPolynomial.eval (WithLp.ofLp point) (ltPoly piece test) < 0 := by
  rw [Set.isSemialgebraic_iff]
  constructor
  · rintro ⟨pieces, tests, eqPoly, ltPoly, hp⟩
    refine ⟨pieces, tests, eqPoly, ltPoly, ?_⟩
    -- Keep the polynomials and evaluate them at the unwrapped point.
    intro point
    simpa only [Set.mem_preimage, WithLp.toLp_ofLp] using hp (WithLp.ofLp point)
  · rintro ⟨pieces, tests, eqPoly, ltPoly, hp⟩
    refine ⟨pieces, tests, eqPoly, ltPoly, ?_⟩
    -- In the other direction, apply the presentation at the wrapped point.
    intro point
    simpa only [Set.mem_preimage, WithLp.ofLp_toLp] using hp (WithLp.toLp 2 point)

/-- Relabeling `Function.finiteGraph` by the equivalence at `Fin.last d`
expresses graph membership in terms of `Fin.init` and `Fin.last`. -/
private lemma preimageFiniteGraphFinLast {d : ℕ} (graphFunction : (Fin d → ℝ) → WithTop ℝ) :
    (fun point : Fin (d + 1) → ℝ ↦ point ∘ (finSuccEquiv' (Fin.last d)).symm) ⁻¹'
        Function.finiteGraph graphFunction =
      {point | graphFunction (Fin.init point) = (point (Fin.last d) : WithTop ℝ)} := by
  ext point
  -- The coordinates indexed by `some` give the input tuple in its original order.
  have inputCoords : (point ∘ (finSuccEquiv' (Fin.last d)).symm) ∘ some = Fin.init point := by
    funext index
    simp only [Function.comp_apply, finSuccEquiv'_symm_some, Fin.succAbove_last_apply, Fin.init]
  -- The coordinate indexed by `none` is the last one, which stores the graph value.
  simp only [Set.mem_preimage, Function.mem_finiteGraph, Set.mem_ofPred_eq, inputCoords,
    Function.comp_apply, finSuccEquiv'_symm_none]

/-- A `WithTop ℝ`-valued function on real Euclidean space is semialgebraic in its coordinates
exactly when its real graph is semialgebraic, with the output in the last coordinate. -/
theorem Function.isSemialgebraic_euclidean_iff {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → WithTop ℝ) :
    Function.isSemialgebraic (h ∘ WithLp.toLp 2) ↔
      Set.isSemialgebraic {point : Fin (d + 1) → ℝ |
        h (WithLp.toLp 2 (Fin.init point)) = (point (Fin.last d) : WithTop ℝ)} := by
  -- Transfer semialgebraicity along the coordinate equivalence, then identify the graph.
  simpa only [← Function.isSemialgebraic_iff, preimageFiniteGraphFinLast, Function.comp_apply] using
    (Set.isSemialgebraic_preimage_iff (finSuccEquiv' (Fin.last d)).symm
      (Function.finiteGraph (h ∘ WithLp.toLp 2))).symm
