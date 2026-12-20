/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.Ladder
public import ReasLib.Probability.Process.Markov.Escape
public import ReasLib.Probability.RandomWalk.DirichletPrinciple
import ReasLib.Probability.RandomWalk.Voltage
import ReasLib.Probability.RandomWalk.ConductanceKernel
import ReasLib.Probability.Kernel.Matrix.Integral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Effective conductance and escape on the crossed ladder

On the seven-column crossed ladder with unit edge conductances, put voltage
zero and one at the upper and lower endpoints of the central rung and one
half elsewhere. This potential satisfies Kirchhoff's law away from the
terminals and gives effective conductance three between them.

For simple random walk started at the upper endpoint, averaging the voltage
over its five neighbors gives probability `3 / 5` of reaching the lower
endpoint before the first positive return to the upper endpoint.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open MeasureTheory SimpleGraph
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

universe u

namespace ProbabilityTheory.CrossedLadder

/-- The unit-voltage potential on the seven-column crossed ladder is zero at the upper
endpoint of the central rung, one at the lower endpoint, and one half elsewhere. -/
private def crossedLadderVoltage (x : Ladder7Vertex) : ℝ :=
  @ite ℝ (x = ladder7Upper) (inferInstance : Decidable (x = ladder7Upper)) 0
    (@ite ℝ (x = ladder7Lower) (inferInstance : Decidable (x = ladder7Lower)) 1 (1 / 2))

/-- The unit-voltage potential has antisymmetric currents and satisfies Kirchhoff's law off
the two endpoints of the central rung. -/
private theorem crossedLadderVoltage_isElectricalPotential :
    IsElectricalPotential (simpleGraphWeights crossedLadderGraph7)
      ({ladder7Upper, ladder7Lower} : Set Ladder7Vertex) crossedLadderVoltage := by
  classical
  refine
    { antisymm := ?_
      netFlowAt_eq_zero := ?_ }
  · -- Ohm-law currents are antisymmetric because the conductance family is
    -- symmetric and the voltage drop changes sign when the edge orientation is reversed.
    intro x y
    rw [electricalCurrent_apply, electricalCurrent_apply,
      simpleGraphWeights_symmetric crossedLadderGraph7 x y]
    ring
  · intro x hx
    -- Away from the terminals, every crossed-ladder vertex either only sees the
    -- constant value `1 / 2`, or sees both boundary values symmetrically, so the net flow is `0`.
    rcases x with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp at hx <;>
      simp <;>
      rw [netFlowAt_def, Fintype.sum_prod_type] <;>
      repeat rw [Fin.sum_univ_succ] <;>
      repeat rw [Fin.sum_univ_zero] <;>
      simp <;>
      norm_num [electricalCurrent_apply, crossedLadderVoltage,
        crossedLadderGraph7, lexProd_adj, simpleGraphWeights, pathGraph_adj]

/-- The net outward current at the lower endpoint is three under the unit-voltage potential. -/
private theorem crossedLadderBoundaryCurrent_eq_three :
    netFlowOnSet (electricalCurrent (simpleGraphWeights crossedLadderGraph7) crossedLadderVoltage)
      ({ladder7Lower} : Set Ladder7Vertex) = 3 := by
  classical
  let leftBottom : Ladder7Vertex := (⟨2, by decide⟩, ⟨0, by decide⟩)
  let leftTop : Ladder7Vertex := (⟨2, by decide⟩, ⟨1, by decide⟩)
  let rightBottom : Ladder7Vertex := (⟨4, by decide⟩, ⟨0, by decide⟩)
  let rightTop : Ladder7Vertex := (⟨4, by decide⟩, ⟨1, by decide⟩)
  let s : Finset Ladder7Vertex :=
    {ladder7Upper, leftBottom, leftTop, rightBottom, rightTop}
  have hzero :
      ∀ y ∉ s,
        electricalCurrent (simpleGraphWeights crossedLadderGraph7) crossedLadderVoltage
          ladder7Lower y = 0 := by
    intro y hy
    rcases y with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [s, leftBottom, leftTop, rightBottom, rightTop, ladder7Upper, ladder7Lower,
        electricalCurrent_apply, crossedLadderVoltage, crossedLadderGraph7, lexProd_adj, simpleGraphWeights,
        pathGraph_adj] at hy ⊢
  rw [netFlowOnSet_def]
  simp
  let f : Ladder7Vertex → ℝ :=
    fun y ↦
      electricalCurrent (simpleGraphWeights crossedLadderGraph7) crossedLadderVoltage
        ladder7Lower y
  have hsum :
      (∑ y : Ladder7Vertex, f y) = Finset.sum s f := by
    simpa only [f] using
      (Finset.sum_subset (s₁ := s) (s₂ := (Finset.univ : Finset Ladder7Vertex))
        (by intro y hy; simp)
        (by
          intro y _ hy
          exact hzero y (by simpa [s] using hy))).symm
  calc
    ∑ y : Ladder7Vertex, f y = Finset.sum s f := hsum
    _ = 3 := by
          norm_num [f, s, leftBottom, leftTop, rightBottom, rightTop, ladder7Upper,
            ladder7Lower, electricalCurrent_apply, crossedLadderVoltage, crossedLadderGraph7, lexProd_adj,
            simpleGraphWeights, pathGraph_adj]

/-- The upper endpoint of the central rung has total conductance five with unit edge weights. -/
private theorem crossedLadderConductance_at_a_eq_five :
    conductance (simpleGraphWeights crossedLadderGraph7) ladder7Upper = 5 := by
  classical
  let leftBottom : Ladder7Vertex := (⟨2, by decide⟩, ⟨0, by decide⟩)
  let leftTop : Ladder7Vertex := (⟨2, by decide⟩, ⟨1, by decide⟩)
  let rightBottom : Ladder7Vertex := (⟨4, by decide⟩, ⟨0, by decide⟩)
  let rightTop : Ladder7Vertex := (⟨4, by decide⟩, ⟨1, by decide⟩)
  let s : Finset Ladder7Vertex :=
    {ladder7Lower, leftBottom, leftTop, rightBottom, rightTop}
  have hzero :
      ∀ y ∉ s, simpleGraphWeights crossedLadderGraph7 ladder7Upper y = 0 := by
    intro y hy
    rcases y with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [s, leftBottom, leftTop, rightBottom, rightTop, ladder7Upper, ladder7Lower,
        crossedLadderGraph7, lexProd_adj, simpleGraphWeights, pathGraph_adj] at hy ⊢
  rw [conductance, tsum_eq_sum hzero]
  have hone :
      ∀ y ∈ s, simpleGraphWeights crossedLadderGraph7 ladder7Upper y = 1 := by
    intro y hy
    rcases y with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [s, leftBottom, leftTop, rightBottom, rightTop, ladder7Upper, ladder7Lower,
        crossedLadderGraph7, lexProd_adj, simpleGraphWeights, pathGraph_adj] at hy ⊢
  calc
    Finset.sum s (fun y ↦ simpleGraphWeights crossedLadderGraph7 ladder7Upper y)
        = Finset.sum s (fun _ ↦ (1 : ℝ≥0∞)) := by
            refine Finset.sum_congr rfl ?_
            intro y hy
            exact hone y hy
    _ = 5 := by
          norm_num [s, leftBottom, leftTop, rightBottom, rightTop]

/-- The explicit crossed-ladder voltage vanishes at the upper endpoint. -/
private theorem crossedLadderVoltage_at_a :
    crossedLadderVoltage ladder7Upper = 0 := by
  simp [crossedLadderVoltage]

/-- The explicit crossed-ladder voltage is one at the lower endpoint. -/
private theorem crossedLadderVoltage_at_z :
    crossedLadderVoltage ladder7Lower = 1 := by
  simp [crossedLadderVoltage, ladder7Upper, ladder7Lower]

/-- Off the two endpoints of the central rung, the crossed-ladder voltage equals one half. -/
private theorem crossedLadderVoltage_eq_half_of_not_mem_boundary {x : Ladder7Vertex}
    (hx : x ∉ ladder7Boundary) :
    crossedLadderVoltage x = (1 / 2 : ℝ) := by
  have hxa : x ≠ ladder7Upper := by
    intro h
    exact hx (by simp [ladder7Boundary, h])
  have hxz : x ≠ ladder7Lower := by
    intro h
    exact hx (by simp [ladder7Boundary, h])
  simp [crossedLadderVoltage, hxa, hxz]

/-- The ordinary ladder graph sits inside the crossed ladder. -/
private theorem simpleLadderGraph_le_crossedLadderGraph :
    ladderGraph7 ≤ crossedLadderGraph7 := by
  intro x y hxy
  have hxy' : (pathGraph 7 □ pathGraph 2).Adj x y := by
    simpa [ladderGraph7] using hxy
  rw [crossedLadderGraph7, lexProd_adj]
  rcases (boxProd_adj.mp hxy') with hcol | hrow
  · exact Or.inl hcol.1
  · exact Or.inr ⟨hrow.2, hrow.1⟩

/-- The crossed ladder is connected because it contains the connected
simple ladder graph. -/
private theorem crossedLadder_connected :
    crossedLadderGraph7.Connected := by
  have hsimple : ladderGraph7.Connected := by
    simpa [ladderGraph7] using
      (connected_boxProd).2
        ⟨by simpa using (pathGraph_connected 6),
          by simpa using (pathGraph_connected 1)⟩
  exact hsimple.mono simpleLadderGraph_le_crossedLadderGraph

/-- The crossed-ladder voltage agrees with the zero-one Dirichlet datum on the central rung,
with zero at the upper endpoint. -/
private theorem crossedLadderVoltage_eqOn_boundary :
    Set.EqOn crossedLadderVoltage
      (fun z : Ladder7Vertex ↦ @ite ℝ (z = ladder7Lower) (Classical.propDecidable _) 1 0)
      ({ladder7Upper, ladder7Lower} : Set Ladder7Vertex) := by
  -- The boundary has only the two marked vertices, whose voltage values are known.
  intro z hz
  rcases (show z = ladder7Upper ∨ z = ladder7Lower by simpa using hz) with rfl | rfl
  · simpa only [ite_eq_right (show ladder7Upper ≠ ladder7Lower by decide)]
      using crossedLadderVoltage_at_a
  · simp [crossedLadderVoltage_at_z]

/-- With unit edge conductances, the effective conductance between the endpoints of the
central rung of the seven-column crossed ladder is three. -/
theorem effectiveConductance_eq_three :
    Dirichlet.effectiveConductance (simpleGraphWeights crossedLadderGraph7)
      ({ladder7Upper} : Set Ladder7Vertex) {ladder7Lower} = 3 := by
  have hA : ({ladder7Upper} : Set Ladder7Vertex).Nonempty := Set.singleton_nonempty _
  have hZ : ({ladder7Lower} : Set Ladder7Vertex).Nonempty := Set.singleton_nonempty _
  have hdisj : Disjoint ({ladder7Upper} : Set Ladder7Vertex) {ladder7Lower} := by
    simp [ladder7Upper, ladder7Lower]
  have hA0 : Set.EqOn crossedLadderVoltage (fun _ ↦ 0) ({ladder7Upper} : Set Ladder7Vertex) := by
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact crossedLadderVoltage_at_a
  have hZ1 : Set.EqOn crossedLadderVoltage (fun _ ↦ 1) ({ladder7Lower} : Set Ladder7Vertex) := by
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact crossedLadderVoltage_at_z
  have hu : IsElectricalPotential (simpleGraphWeights crossedLadderGraph7)
      (({ladder7Upper} : Set Ladder7Vertex) ∪ {ladder7Lower}) crossedLadderVoltage := by
    simpa only [Set.singleton_union] using crossedLadderVoltage_isElectricalPotential
  rw [Dirichlet.effectiveConductance_eq_netFlowOnSet hA hZ hdisj hu hA0 hZ1]
  exact crossedLadderBoundaryCurrent_eq_three

/-- The simple random walk from the upper endpoint averages an observable uniformly over the
lower endpoint and both vertices in each adjacent column. -/
private theorem crossedLadderKernelIntegral_eq_neighborAverage_at_a
    {p : Ladder7Vertex → Ladder7Vertex → ℝ≥0∞}
    [hSimple : IsSimpleRandomWalk p crossedLadderGraph7] (g : Ladder7Vertex → ℝ) :
    ∫ y, g y ∂discreteMatrixKernel p ladder7Upper =
      (g ladder7Lower + g (⟨2, by decide⟩, ⟨0, by decide⟩) +
          g (⟨2, by decide⟩, ⟨1, by decide⟩) + g (⟨4, by decide⟩, ⟨0, by decide⟩) +
          g (⟨4, by decide⟩, ⟨1, by decide⟩)) / 5 := by
  classical
  let leftBottom : Ladder7Vertex := (⟨2, by decide⟩, ⟨0, by decide⟩)
  let leftTop : Ladder7Vertex := (⟨2, by decide⟩, ⟨1, by decide⟩)
  let rightBottom : Ladder7Vertex := (⟨4, by decide⟩, ⟨0, by decide⟩)
  let rightTop : Ladder7Vertex := (⟨4, by decide⟩, ⟨1, by decide⟩)
  have hrow :
      ∫ y, g y ∂discreteMatrixKernel p ladder7Upper =
        ∑ y : Ladder7Vertex, (p ladder7Upper y).toReal * g y := by
    rw [integral_discreteMatrixKernel_eq_tsum_of_summable_norm hSimple.isStochasticMatrix
      g ladder7Upper Summable.of_finite, tsum_fintype]
  have hweight :
      ∀ y : Ladder7Vertex,
        (p ladder7Upper y).toReal =
          if y = ladder7Lower ∨ y = leftBottom ∨ y = leftTop ∨ y = rightBottom ∨ y = rightTop then
            (1 / 5 : ℝ)
          else 0 := by
    intro y
    rw [hSimple.transition_eq
      ladder7Upper y, ENNReal.toReal_div]
    rw [crossedLadderConductance_at_a_eq_five]
    rcases y with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [leftBottom, leftTop, rightBottom, rightTop, ladder7Upper, ladder7Lower,
        crossedLadderGraph7, lexProd_adj, simpleGraphWeights, pathGraph_adj]
  -- Convert the kernel integral into the finite row sum, then use the explicit
  -- five-neighbor transition weights from the upper endpoint.
  calc
    ∫ y, g y ∂discreteMatrixKernel p ladder7Upper
        = ∑ y : Ladder7Vertex, (p ladder7Upper y).toReal * g y := hrow
    _ = ∑ y : Ladder7Vertex,
          (if y = ladder7Lower ∨ y = leftBottom ∨ y = leftTop ∨ y = rightBottom ∨ y = rightTop then
            (1 / 5 : ℝ)
          else 0) * g y := by
            refine Finset.sum_congr rfl ?_
            intro y hy
            rw [hweight y]
    _ = (g ladder7Lower + g leftBottom + g leftTop + g rightBottom + g rightTop) / 5 := by
          rw [Fintype.sum_prod_type]
          repeat rw [Fin.sum_univ_succ]
          repeat rw [Fin.sum_univ_zero]
          simp [leftBottom, leftTop, rightBottom, rightTop, ladder7Lower]
          ring

/-- In any realization of simple random walk on the seven-column crossed ladder started at the
upper endpoint of the central rung, the probability of hitting the lower endpoint before the
first strictly positive return to the upper endpoint is three fifths. -/
theorem escape_eq_three_fifths {Ω : Type u} [MeasurableSpace Ω]
    {p : Ladder7Vertex → Ladder7Vertex → ℝ≥0∞}
    (P : Ladder7Vertex → ProbabilityMeasure Ω) (X : ℕ → Ω → Ladder7Vertex)
    [hSimple : IsSimpleRandomWalk p crossedLadderGraph7]
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X] :
    escapeToSetProbability P X ladder7Upper {ladder7Lower} = (3 / 5 : ℝ≥0∞) := by
  have haz : ladder7Upper ≠ ladder7Lower := by decide
  rw [escapeToSingletonProbability_eq_integral_firstHit (p := p) haz]
  have hIrred := hSimple.isIrreducible_of_preconnected crossedLadder_connected.preconnected
  have hvoltage (y : Ladder7Vertex) :
      F_A P X {ladder7Upper} y ladder7Lower = crossedLadderVoltage y :=
    (voltage_eq_probability_hit_one_before_zero (p := p) (P := P) (X := X) (x := y)
      (hIrred := hIrred) crossedLadderVoltage_isElectricalPotential
      crossedLadderVoltage_eqOn_boundary).symm
  simp only [hvoltage]
  rw [crossedLadderKernelIntegral_eq_neighborAverage_at_a (p := p), crossedLadderVoltage_at_z]
  rw [crossedLadderVoltage_eq_half_of_not_mem_boundary
        (x := (⟨2, by decide⟩, ⟨0, by decide⟩)) (by simp [ladder7Boundary, ladder7Upper, ladder7Lower]),
      crossedLadderVoltage_eq_half_of_not_mem_boundary
        (x := (⟨2, by decide⟩, ⟨1, by decide⟩)) (by simp [ladder7Boundary, ladder7Upper, ladder7Lower]),
      crossedLadderVoltage_eq_half_of_not_mem_boundary
        (x := (⟨4, by decide⟩, ⟨0, by decide⟩)) (by simp [ladder7Boundary, ladder7Upper, ladder7Lower]),
      crossedLadderVoltage_eq_half_of_not_mem_boundary
        (x := (⟨4, by decide⟩, ⟨1, by decide⟩)) (by simp [ladder7Boundary, ladder7Upper, ladder7Lower])]
  rw [show ((1 + 1 / 2 + 1 / 2 + 1 / 2 + 1 / 2) / 5 : ℝ) = 3 / 5 by norm_num,
    ENNReal.ofReal_div_of_pos (show (0 : ℝ) < 5 by norm_num)]
  norm_num

end ProbabilityTheory.CrossedLadder
