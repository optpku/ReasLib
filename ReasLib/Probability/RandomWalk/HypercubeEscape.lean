/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.RandomWalk.Hypercube
public import ReasLib.Probability.Process.Markov.Escape
public import ReasLib.Probability.RandomWalk.Conductance
import ReasLib.Probability.RandomWalk.Voltage
import ReasLib.Probability.RandomWalk.ConductanceKernel
import ReasLib.Probability.Kernel.Matrix.Integral
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Escape between opposite corners of the four-dimensional cube

The voltage between the all-false and all-true vertices depends only on Hamming
weight. It has boundary values zero and one and satisfies Kirchhoff's law at
every other vertex for unit edge conductances.

Each of the four neighbors of the all-false corner has voltage `3 / 8`.
Averaging their voltages gives the probability that simple random walk reaches
the all-true corner before its first positive return to the all-false corner.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

universe u

namespace ProbabilityTheory.Hypercube

/-- The explicit opposite-corner voltage on the 4-cube, indexed by
Hamming layer. -/
private def cornerVoltageFour (x : Vertex 4) : ℝ :=
  match hammingDist x (zeroVertex 4) with
  | 0 => 0
  | 1 => 3 / 8
  | 2 => 1 / 2
  | 3 => 5 / 8
  | _ => 1

/-- A hypercube state can be rewritten by its four coordinates. -/
private theorem vertexFour_eq_fromCoords (x : Vertex 4) :
    x =
      (fun i : Fin 4 ↦
        match (i : ℕ) with
        | 0 => x 0
        | 1 => x 1
        | 2 => x 2
        | _ => x 3) := by
  -- Proof comment: on `Fin 4`, the four coordinate values determine the whole function.
  ext i
  fin_cases i <;> rfl

/-- The Hamming weight of an explicit four-coordinate state is the
sum of its Boolean coordinates. -/
private theorem hammingWeightFour_fromCoords
    (b0 b1 b2 b3 : Bool) :
    hammingDist (fun i : Fin 4 ↦
      match (i : ℕ) with
      | 0 => b0
      | 1 => b1
      | 2 => b2
      | _ => b3) (zeroVertex 4) =
        Bool.toNat b0 + Bool.toNat b1 + Bool.toNat b2 + Bool.toNat b3 := by
  unfold hammingDist
  rw [show (Finset.univ.filter (fun i : Fin 4 ↦
      (match (i : ℕ) with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) ≠ zeroVertex 4 i)) =
      Finset.univ.filter (fun i : Fin 4 ↦
        (match (i : ℕ) with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) = true) by
    ext i
    simp only [Finset.mem_filter, zeroVertex, Finset.mem_univ, true_and]
    cases (match (i : ℕ) with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) <;> simp]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Flipping coordinate `0` of an explicit four-bit state only
changes the first coordinate. -/
private theorem flipAt_zero_fromCoords (b0 b1 b2 b3 : Bool) :
    flipAt
        (fun i : Fin 4 ↦
          match (i : ℕ) with
          | 0 => b0
          | 1 => b1
          | 2 => b2
          | _ => b3) 0 =
      (fun i : Fin 4 ↦
        match (i : ℕ) with
        | 0 => !b0
        | 1 => b1
        | 2 => b2
        | _ => b3) := by
  ext i
  fin_cases i <;> simp [flipAt]

/-- Flipping coordinate `1` of an explicit four-bit state only
changes the second coordinate. -/
private theorem flipAt_one_fromCoords (b0 b1 b2 b3 : Bool) :
    flipAt
        (fun i : Fin 4 ↦
          match (i : ℕ) with
          | 0 => b0
          | 1 => b1
          | 2 => b2
          | _ => b3) 1 =
      (fun i : Fin 4 ↦
        match (i : ℕ) with
        | 0 => b0
        | 1 => !b1
        | 2 => b2
        | _ => b3) := by
  ext i
  fin_cases i <;> simp [flipAt]

/-- Flipping coordinate `2` of an explicit four-bit state only
changes the third coordinate. -/
private theorem flipAt_two_fromCoords (b0 b1 b2 b3 : Bool) :
    flipAt
        (fun i : Fin 4 ↦
          match (i : ℕ) with
          | 0 => b0
          | 1 => b1
          | 2 => b2
          | _ => b3) 2 =
      (fun i : Fin 4 ↦
        match (i : ℕ) with
        | 0 => b0
        | 1 => b1
        | 2 => !b2
        | _ => b3) := by
  ext i
  fin_cases i <;> simp [flipAt]

/-- Flipping coordinate `3` of an explicit four-bit state only
changes the fourth coordinate. -/
private theorem flipAt_three_fromCoords (b0 b1 b2 b3 : Bool) :
    flipAt
        (fun i : Fin 4 ↦
          match (i : ℕ) with
          | 0 => b0
          | 1 => b1
          | 2 => b2
          | _ => b3) 3 =
      (fun i : Fin 4 ↦
        match (i : ℕ) with
        | 0 => b0
        | 1 => b1
        | 2 => b2
        | _ => !b3) := by
  ext i
  fin_cases i <;> simp [flipAt]

/-- The target all-true corner lies in Hamming layer `4`. -/
private theorem hammingWeight_oneVertex_four :
    hammingDist (oneVertex 4) (zeroVertex 4) = 4 := by
  -- All four coordinates differ from the all-false corner.
  simp [hammingDist, oneVertex, zeroVertex]

/-- The two distinguished boundary vertices of the four-cube are distinct. -/
private theorem zeroVertex_ne_oneVertex_four :
    zeroVertex 4 ≠ oneVertex 4 := by
  -- The opposite corners lie in different Hamming layers.
  intro h
  have hweight := congrArg (fun x ↦ hammingDist x (zeroVertex 4)) h
  simp [hammingDist_self, hammingWeight_oneVertex_four] at hweight

/-- Every one-step neighbor of the all-false corner lies in Hamming layer `1`. -/
private theorem hammingWeight_flipAt_zeroVertex_four (i : Fin 4) :
    hammingDist (flipAt (zeroVertex 4) i) (zeroVertex 4) = 1 := by
  -- Flipping one coordinate of the all-false corner produces a single true coordinate.
  fin_cases i <;> decide

/-- The explicit voltage vanishes at the all-false corner. -/
private theorem cornerVoltageFour_zeroVertex :
    cornerVoltageFour (zeroVertex 4) = 0 := by
  -- Proof comment: this is the layer-`0` boundary condition of the explicit potential.
  simp [cornerVoltageFour, hammingDist_self]

/-- The explicit voltage equals `1` at the all-true corner. -/
private theorem cornerVoltageFour_oneVertex :
    cornerVoltageFour (oneVertex 4) = 1 := by
  -- Proof comment: this is the layer-`4` boundary condition of the explicit potential.
  simp [cornerVoltageFour, hammingWeight_oneVertex_four]

/-- Every one-step neighbor of the all-false corner has explicit voltage `3 / 8`. -/
private theorem cornerVoltageFour_flipAt_zeroVertex (i : Fin 4) :
    cornerVoltageFour (flipAt (zeroVertex 4) i) = 3 / 8 := by
  -- Proof comment: all four neighbors of the all-false corner lie in the first Hamming layer.
  simp [cornerVoltageFour, hammingWeight_flipAt_zeroVertex_four i]

/-- The explicit voltages on the four neighbors of the all-false corner sum to
`3 / 2`. -/
private theorem sum_cornerVoltageFour_flipAt_zeroVertex :
    ∑ i : Fin 4, cornerVoltageFour (flipAt (zeroVertex 4) i) = 3 / 2 := by
  -- Proof comment: each of the four neighbors contributes the same layer-`1` value `3 / 8`.
  norm_num [cornerVoltageFour_flipAt_zeroVertex]

/-- The average voltage on the four neighbors of the all-false corner is `3 / 8`. -/
private theorem cornerVoltageFour_neighborAverage :
    (∑ i : Fin 4, cornerVoltageFour (flipAt (zeroVertex 4) i)) / 4 = 3 / 8 := by
  rw [sum_cornerVoltageFour_flipAt_zeroVertex]
  norm_num

/-- The total outgoing current is the sum of voltage drops over the coordinate flips. -/
private theorem netFlow_cornerVoltageFour_eq_flipSum (x : Vertex 4) :
    netFlowAt (electricalCurrent (simpleGraphWeights (graph 4)) cornerVoltageFour) x =
      ∑ i : Fin 4, (cornerVoltageFour x - cornerVoltageFour (flipAt x i)) := by
  classical
  rw [← sum_flipNeighbors x (fun y ↦ cornerVoltageFour x - cornerVoltageFour y), netFlowAt]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : (graph 4).Adj x y <;> simp [electricalCurrent_apply, simpleGraphWeights, h]

/-- Off the two corners, the four flipped-neighbor voltages
average back to the voltage at the current Hamming layer. -/
private theorem sum_cornerVoltageFour_flipAt
    (x : Vertex 4) (hx : x ∉ ({zeroVertex 4, oneVertex 4} : Set (Vertex 4))) :
    ∑ i : Fin 4, cornerVoltageFour (flipAt x i) = 4 * cornerVoltageFour x := by
  -- Normalize the arbitrary hypercube state to its four Boolean coordinates and
  -- then close the three interior Hamming-layer cases by the resulting finite case split.
  rw [vertexFour_eq_fromCoords x] at hx ⊢
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3
  all_goals
    first
      | simp [h0, h1, h2, h3] at hx
        contradiction
      | rw [Fin.sum_univ_four, flipAt_zero_fromCoords, flipAt_one_fromCoords,
          flipAt_two_fromCoords, flipAt_three_fromCoords]
        simp [cornerVoltageFour, hammingWeightFour_fromCoords]
        norm_num

/-- The opposite-corner voltage has antisymmetric currents and zero net current at every
vertex other than the two corners. -/
private theorem cornerVoltageFour_isElectricalPotential :
    IsElectricalPotential (simpleGraphWeights (graph 4))
      ({zeroVertex 4, oneVertex 4} : Set (Vertex 4)) cornerVoltageFour := by
  refine
    { antisymm := ?_
      netFlowAt_eq_zero := ?_ }
  · -- Proof comment: Ohm-law currents are antisymmetric because the hypercube conductance family
    -- is symmetric and reversing the edge flips the voltage drop sign.
    intro x y
    rw [electricalCurrent_apply, electricalCurrent_apply,
      simpleGraphWeights_symmetric (graph 4) x y]
    ring
  · intro x hx
    have hneighbor :
        ∑ i : Fin 4, cornerVoltageFour (flipAt x i) = 4 * cornerVoltageFour x :=
      sum_cornerVoltageFour_flipAt x hx
    -- The layer-average identity makes the sum of the four voltage drops vanish.
    rw [netFlow_cornerVoltageFour_eq_flipSum x]
    calc
      ∑ i : Fin 4, (cornerVoltageFour x - cornerVoltageFour (flipAt x i))
          = ∑ i : Fin 4, cornerVoltageFour x - ∑ i : Fin 4, cornerVoltageFour (flipAt x i) := by
              simp [Finset.sum_sub_distrib]
      _ = 4 * cornerVoltageFour x - ∑ i : Fin 4, cornerVoltageFour (flipAt x i) := by
            simp
      _ = 0 := by
            rw [hneighbor]
            ring

/-- The layer voltage agrees with the zero-one datum at the two opposite corners. -/
private theorem cornerVoltageFour_eqOn_boundary :
    Set.EqOn cornerVoltageFour
      (fun z : Vertex 4 ↦ @ite ℝ (z = oneVertex 4) (Classical.propDecidable _) 1 0)
      ({zeroVertex 4, oneVertex 4} : Set (Vertex 4)) := by
  intro z hz
  -- Proof comment: the boundary has exactly the two marked vertices, whose voltage values are
  -- already normalized.
  rcases (show z = zeroVertex 4 ∨ z = oneVertex 4 by simpa using hz) with rfl | rfl
  · simp [cornerVoltageFour_zeroVertex, zeroVertex_ne_oneVertex_four]
  · simp [cornerVoltageFour_oneVertex]

/-- The all-false corner of the four-cube has total unit conductance four. -/
private theorem conductance_zeroVertex_four :
    conductance (simpleGraphWeights (graph 4)) (zeroVertex 4) = 4 := by
  classical
  rw [conductance, tsum_fintype]
  change (∑ y : Vertex 4, if (graph 4).Adj (zeroVertex 4) y then (1 : ℝ≥0∞) else 0) = 4
  rw [sum_flipNeighbors (zeroVertex 4) (fun _ ↦ (1 : ℝ≥0∞))]
  simp

variable {Ω : Type u} [MeasurableSpace Ω]
variable {p : Vertex 4 → Vertex 4 → ℝ≥0∞}
variable {P : Vertex 4 → ProbabilityMeasure Ω} {X : ℕ → Ω → Vertex 4}
variable [hSimple : IsSimpleRandomWalk p (graph 4)]
variable [hMarkov : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]

include hSimple in
/-- The transition row at the all-false corner averages a real observable over the four flips. -/
private theorem integral_kernel_zeroVertex_four (g : Vertex 4 → ℝ) :
    ∫ y, g y ∂(discreteMatrixKernel p (zeroVertex 4)) =
      (∑ i : Fin 4, g (flipAt (zeroVertex 4) i)) / 4 := by
  classical
  rw [integral_discreteMatrixKernel_eq_tsum_of_summable_norm hSimple.isStochasticMatrix
    g (zeroVertex 4) Summable.of_finite, tsum_fintype]
  calc
    ∑ y : Vertex 4, (p (zeroVertex 4) y).toReal * g y =
        ∑ y : Vertex 4, if (graph 4).Adj (zeroVertex 4) y then (1 / 4 : ℝ) * g y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [hSimple.transition_eq (zeroVertex 4) y, conductance_zeroVertex_four, ENNReal.toReal_div]
      by_cases h : (graph 4).Adj (zeroVertex 4) y <;> norm_num [simpleGraphWeights, h]
    _ = ∑ i : Fin 4, (1 / 4 : ℝ) * g (flipAt (zeroVertex 4) i) :=
      sum_flipNeighbors (zeroVertex 4) (fun y ↦ (1 / 4 : ℝ) * g y)
    _ = (∑ i : Fin 4, g (flipAt (zeroVertex 4) i)) / 4 := by
      rw [← Finset.mul_sum]
      ring

include p hSimple hMarkov in
/-- For any realization of simple random walk on the four-dimensional Boolean cube, the
probability from the all-false corner of hitting the all-true corner before the first positive
return is `3 / 8`. -/
theorem escape_oppositeCorner_four_eq_three_eighths :
    escapeToSetProbability P X (zeroVertex 4) {oneVertex 4} = (3 / 8 : ℝ≥0∞) := by
  rw [escapeToSingletonProbability_eq_integral_firstHit (p := p) zeroVertex_ne_oneVertex_four]
  have hIrred := hSimple.isIrreducible_of_preconnected (graph_preconnected 4)
  have hvoltage (y : Vertex 4) :
      F_A P X {zeroVertex 4} y (oneVertex 4) = cornerVoltageFour y :=
    (voltage_eq_probability_hit_one_before_zero (p := p) (P := P) (X := X) (x := y)
      (hIrred := hIrred) cornerVoltageFour_isElectricalPotential
      cornerVoltageFour_eqOn_boundary).symm
  simp only [hvoltage]
  rw [integral_kernel_zeroVertex_four (p := p), cornerVoltageFour_neighborAverage,
    ENNReal.ofReal_div_of_pos (show (0 : ℝ) < 8 by norm_num)]
  norm_num

end ProbabilityTheory.Hypercube
