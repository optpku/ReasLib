/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import ReasLib.Analysis.SpecialFunctions.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The Gram matrix of five planar unit vectors

The vectors are ordered by successive turns of `4π/5`. Their Gram entries are cosines
of the angle differences. The resulting matrix has diagonal entries `1`, entries
`-(1 + √5) / 4` on the edges of the five-cycle, and entries `(√5 - 1) / 4`
on the other off-diagonal pairs.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 10.3 and 10.6.
-/

public section

open scoped Matrix

namespace Matrix

noncomputable section

/-- The explicit Gram matrix of five planar unit vectors with consecutive angle `4π/5`.
Its diagonal is `1`, its five-cycle edge entries are `-(1 + √5) / 4`, and its other
off-diagonal entries are `(√5 - 1) / 4`. -/
@[expose] def pentagonGram : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, -(1 + Real.sqrt 5) / 4, (Real.sqrt 5 - 1) / 4, (Real.sqrt 5 - 1) / 4,
      -(1 + Real.sqrt 5) / 4;
    -(1 + Real.sqrt 5) / 4, 1, -(1 + Real.sqrt 5) / 4, (Real.sqrt 5 - 1) / 4,
      (Real.sqrt 5 - 1) / 4;
    (Real.sqrt 5 - 1) / 4, -(1 + Real.sqrt 5) / 4, 1, -(1 + Real.sqrt 5) / 4,
      (Real.sqrt 5 - 1) / 4;
    (Real.sqrt 5 - 1) / 4, (Real.sqrt 5 - 1) / 4, -(1 + Real.sqrt 5) / 4, 1,
      -(1 + Real.sqrt 5) / 4;
    -(1 + Real.sqrt 5) / 4, (Real.sqrt 5 - 1) / 4, (Real.sqrt 5 - 1) / 4,
      -(1 + Real.sqrt 5) / 4, 1]

/-- The planar unit vectors at angles `0, 4π/5, 8π/5, 12π/5, 16π/5`, with cosine
as the first coordinate and sine as the second. -/
@[expose] def pentagonVectors : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦
    WithLp.toLp 2
      (![Real.cos (4 * Real.pi * (i : ℝ) / 5), Real.sin (4 * Real.pi * (i : ℝ) / 5)] :
        Fin 2 → ℝ)

/-- Each Gram entry is the cosine of the angle difference between the corresponding
pentagon vectors. -/
lemma gram_pentagonVectors_apply (i j : Fin 5) :
    Matrix.gram ℝ pentagonVectors i j =
      Real.cos ((4 * Real.pi / 5) * ((j : ℝ) - i)) := by
  -- Expand the inner product in `ℝ²` and collapse it with the cosine-difference identity.
  rw [Matrix.gram_apply]
  simp [pentagonVectors, PiLp.inner_apply]
  rw [← Real.cos_sub]
  ring_nf

/-- The cosine of `8π/5` equals the distance-two pentagon entry `(√5 - 1) / 4`. -/
private lemma cos_eight_pi_div_five :
    Real.cos (8 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  -- Move `8π/5` back to `2π/5` with the `2π - x` cosine identity.
  have hangle : 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by
    ring
  rw [hangle, Real.cos_two_pi_sub, Real.cos_two_pi_div_five]

/-- The cosine of `12π/5` equals the distance-two pentagon entry `(√5 - 1) / 4`. -/
private lemma cos_twelve_pi_div_five :
    Real.cos (12 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  -- Peel off one full turn and reuse the `2π/5` value.
  have hangle : 12 * Real.pi / 5 = 2 * Real.pi + 2 * Real.pi / 5 := by
    ring
  rw [hangle, add_comm, Real.cos_add_two_pi, Real.cos_two_pi_div_five]

/-- In normalized form, the adjacent pentagon cosine at `4π/5` is `(-√5 + -1) / 4`. -/
private lemma cos_step_one :
    Real.cos (4 * Real.pi / 5) = (-Real.sqrt 5 + -1) / 4 := by
  simpa [neg_add_rev] using Real.cos_four_pi_div_five

/-- At two angle increments of `4π/5`, the cosine gives the distance-two entry
`(√5 - 1) / 4`. -/
private lemma cos_step_two :
    Real.cos (4 * Real.pi / 5 * 2) = (Real.sqrt 5 - 1) / 4 := by
  have hangle : 4 * Real.pi / 5 * 2 = 8 * Real.pi / 5 := by
    ring
  rw [hangle, cos_eight_pi_div_five]

/-- At three angle increments of `4π/5`, the cosine gives the distance-two entry
`(√5 - 1) / 4`. -/
private lemma cos_step_three :
    Real.cos (4 * Real.pi / 5 * 3) = (Real.sqrt 5 - 1) / 4 := by
  have hangle : 4 * Real.pi / 5 * 3 = 12 * Real.pi / 5 := by
    ring
  rw [hangle, cos_twelve_pi_div_five]

/-- In normalized form, the cosine at four angle increments of `4π/5` is
`(-√5 + -1) / 4`, the entry across the closing edge. -/
private lemma cos_step_four :
    Real.cos (4 * Real.pi / 5 * 4) = (-Real.sqrt 5 + -1) / 4 := by
  have hangle : 4 * Real.pi / 5 * 4 = 16 * Real.pi / 5 := by
    ring
  rw [hangle]
  simpa [neg_add_rev] using Real.cos_sixteen_pi_div_five

/-- The explicit pentagon matrix is the Gram matrix of the planar unit vectors
with angle increment `4π/5`. -/
lemma pentagonGram_eq_gram :
    pentagonGram = Matrix.gram ℝ pentagonVectors := by
  -- Compare the explicit matrix entries against the exact cosine values on the 25 index pairs.
  ext i j
  fin_cases i <;> fin_cases j
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_one
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_two
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_three
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_four
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_one
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_one
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_two
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_three
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_two
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_one
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_one
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_two
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_three
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_two
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_one
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_one
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_four
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_three
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_two
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]
    symm
    exact cos_step_one
  · rw [gram_pentagonVectors_apply]
    norm_num [pentagonGram]

/-- On adjacent pairs of the five-cycle, including the closing edge, the pentagon
Gram matrix has entry `-(1 + √5) / 4`. -/
lemma pentagonGram_apply_of_cycleGraph_adj {i j : Fin 5} (h : (SimpleGraph.cycleGraph 5).Adj i j) :
    pentagonGram i j = -(1 + Real.sqrt 5) / 4 := by
  -- Check the ten actual cycle edges directly; every non-edge case contradicts adjacency.
  fin_cases i <;> fin_cases j
  · exfalso
    simpa [SimpleGraph.cycleGraph_adj'] using h
  · simpa [pentagonGram]
  · exfalso
    rw [SimpleGraph.cycleGraph_adj'] at h
    change (3 : Nat) = 1 ∨ (2 : Nat) = 1 at h
    norm_num at h
  · exfalso
    rw [SimpleGraph.cycleGraph_adj'] at h
    change (2 : Nat) = 1 ∨ (3 : Nat) = 1 at h
    norm_num at h
  · simpa [pentagonGram]
  · simpa [pentagonGram]
  · exfalso
    simpa [SimpleGraph.cycleGraph_adj'] using h
  · simpa [pentagonGram]
  · exfalso
    rw [SimpleGraph.cycleGraph_adj'] at h
    change (3 : Nat) = 1 ∨ (2 : Nat) = 1 at h
    norm_num at h
  · exfalso
    rw [SimpleGraph.cycleGraph_adj'] at h
    change (2 : Nat) = 1 ∨ (3 : Nat) = 1 at h
    norm_num at h
  · exfalso
    rw [SimpleGraph.cycleGraph_adj'] at h
    change (2 : Nat) = 1 ∨ (3 : Nat) = 1 at h
    norm_num at h
  · simpa [pentagonGram]
  · exfalso
    simpa [SimpleGraph.cycleGraph_adj'] using h
  · simpa [pentagonGram]
  · exfalso
    rw [SimpleGraph.cycleGraph_adj'] at h
    change (3 : Nat) = 1 ∨ (2 : Nat) = 1 at h
    norm_num at h
  · exfalso
    rw [SimpleGraph.cycleGraph_adj'] at h
    change (3 : Nat) = 1 ∨ (2 : Nat) = 1 at h
    norm_num at h
  · exfalso
    rw [SimpleGraph.cycleGraph_adj'] at h
    change (2 : Nat) = 1 ∨ (3 : Nat) = 1 at h
    norm_num at h
  · simpa [pentagonGram]
  · exfalso
    simpa [SimpleGraph.cycleGraph_adj'] using h
  · simpa [pentagonGram]
  · simpa [pentagonGram]
  · exfalso
    rw [SimpleGraph.cycleGraph_adj'] at h
    change (3 : Nat) = 1 ∨ (2 : Nat) = 1 at h
    norm_num at h
  · exfalso
    rw [SimpleGraph.cycleGraph_adj'] at h
    change (2 : Nat) = 1 ∨ (3 : Nat) = 1 at h
    norm_num at h
  · simpa [pentagonGram]
  · exfalso
    simpa [SimpleGraph.cycleGraph_adj'] using h

end

end Matrix
