/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.StructuredObjective
public import ReasLib.Analysis.Convex.Conjugate.StrongDual
public import ReasLib.Data.EReal.Function
public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Data.Set.Image

/-!
# Fenchel representations of structured objectives

With zero smooth term, the continuous-dual pairing as the bilinear term,
and the Fenchel conjugate as the dual penalty on its finite domain, the
structured objective is the extended-real supremum of `s(x) - f*(s)`.
When that supremum recovers `f(x)` at a primal point, the structured
objective agrees with `f` there.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Section 6.1.2.
-/

public section

namespace StructuredObjectiveModel

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ)

/-- A structured model with zero smooth part, canonical bidual evaluation, and dual set and
penalty given by the finite domain and real part of the continuous-dual Fenchel conjugate of
`f` has objective equal to the extended-real supremum of evaluation minus the conjugate's
real part over that domain. -/
theorem objective_eq_fenchelSup
    (problem : StructuredObjectiveModel E (StrongDual ℝ E))
    (x : problem.primalSet)
    (hsmooth : problem.smoothPart = 0)
    (hdualSet : problem.dualSet = {s : StrongDual ℝ E |
      strongFenchelConjugate f s ≠ ⊤ ∧ strongFenchelConjugate f s ≠ ⊥})
    (hlinear : problem.linearMap = NormedSpace.inclusionInDoubleDual ℝ E)
    (hdualPenalty : problem.dualPenalty = extendedRealRealPart (strongFenchelConjugate f)) :
    problem.objective x =
      sSup
        ((fun s : StrongDual ℝ E ↦
            ((NormedSpace.inclusionInDoubleDual ℝ E x s -
                extendedRealRealPart (strongFenchelConjugate f) s : ℝ) :
              EReal)) ''
          {s : StrongDual ℝ E |
            strongFenchelConjugate f s ≠ ⊤ ∧ strongFenchelConjugate f s ≠ ⊥}) := by
  rw [problem.objective_apply]
  simp only [problem.saddleFunction_apply]
  rw [← Set.image_eq_range
    (fun s : StrongDual ℝ E ↦
      ((problem.smoothPart x + problem.linearMap x s - problem.dualPenalty s : ℝ) : EReal))
    problem.dualSet, hdualSet, hsmooth, hlinear, hdualPenalty]
  simp only [Pi.zero_apply, zero_add]

/-- If the continuous-dual Fenchel supremum equals `f x` at a primal point `x`, then a
structured model with zero smooth part, canonical bidual evaluation, and the conjugate's
finite domain and real part as its dual set and penalty has objective equal to `f x`. -/
theorem objective_eq_of_eq_fenchelSup
    (problem : StructuredObjectiveModel E (StrongDual ℝ E))
    (x : problem.primalSet)
    (hsmooth : problem.smoothPart = 0)
    (hdualSet : problem.dualSet = {s : StrongDual ℝ E |
      strongFenchelConjugate f s ≠ ⊤ ∧ strongFenchelConjugate f s ≠ ⊥})
    (hlinear : problem.linearMap = NormedSpace.inclusionInDoubleDual ℝ E)
    (hdualPenalty : problem.dualPenalty = extendedRealRealPart (strongFenchelConjugate f))
    (hf :
      ((f x : ℝ) : EReal) =
        sSup
          ((fun s : StrongDual ℝ E ↦
              ((NormedSpace.inclusionInDoubleDual ℝ E x s -
                  extendedRealRealPart (strongFenchelConjugate f) s : ℝ) :
                EReal)) ''
            {s : StrongDual ℝ E |
              strongFenchelConjugate f s ≠ ⊤ ∧ strongFenchelConjugate f s ≠ ⊥})) :
    problem.objective x = (f x : EReal) := by
  exact (objective_eq_fenchelSup f problem x hsmooth hdualSet hlinear hdualPenalty).trans hf.symm

end StructuredObjectiveModel
