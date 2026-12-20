/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.FunctionalAnalysis.SequenceSpace.RationalTimeOperator.Parametrization.SeedComparisons
public import ReasLib.FunctionalAnalysis.SequenceSpace.RationalTimeOperator.Parametrization.LorentzCoordinates.Kernel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The first-axis monotone seed

The affine half-line, fixed detector sequence, and twice-direction anchor form
a seed whose monotone polar is controlled by the Lorentz coordinates.
-/

public section

namespace Lorentz

/-- The first-axis seed consists of the affine half-line through `z` in direction `v`
up to parameter `1 / 2`, the fixed scheduled detector points, and the anchor `2 • v`. -/
def assembledSeed (z v : parametrizedSubspace axisDirection) : Set (C0Seq × L1Seq) :=
  {w | (∃ p : ℝ, p ≤ 1 / 2 ∧ w = (z + p • v : parametrizedSubspace axisDirection)) ∨
    (∃ n : ℕ, w = (seedPoint n : C0Seq × L1Seq)) ∨
    w = ((2 : ℝ) • v : parametrizedSubspace axisDirection)}

/-- Membership in the assembled seed is membership in its affine half-line,
its scheduled detector sequence, or its twice-direction anchor. -/
theorem mem_assembledSeed_iff (z v : parametrizedSubspace axisDirection) (w : C0Seq × L1Seq) :
    w ∈ assembledSeed z v ↔
      (∃ p : ℝ, p ≤ 1 / 2 ∧ w = (z + p • v : parametrizedSubspace axisDirection)) ∨
      (∃ n : ℕ, w = (seedPoint n : C0Seq × L1Seq)) ∨
      w = ((2 : ℝ) • v : parametrizedSubspace axisDirection) :=
  Iff.rfl

/-- Every scheduled detector point belongs to the assembled seed. -/
theorem seedPoint_mem_assembledSeed (z v : parametrizedSubspace axisDirection) (n : ℕ) :
    (seedPoint n : C0Seq × L1Seq) ∈ assembledSeed z v :=
  Or.inr (Or.inl ⟨n, rfl⟩)

/-- The affine point at parameter zero belongs to the assembled seed. -/
theorem base_mem_assembledSeed (z v : parametrizedSubspace axisDirection) :
    (z : C0Seq × L1Seq) ∈ assembledSeed z v := by
  refine Or.inl ⟨0, ?_, ?_⟩
  · norm_num
  · simp

/-- Twice the direction belongs to the assembled seed. -/
theorem two_smul_mem_assembledSeed (z v : parametrizedSubspace axisDirection) :
    (((2 : ℝ) • v : parametrizedSubspace axisDirection) : C0Seq × L1Seq) ∈
      assembledSeed z v := by
  exact Or.inr (Or.inr rfl)

/-- The ambient monotone polar of the assembled seed lies in the first-axis carrier. -/
theorem assembledSeed_polar_subset_carrier (z v : parametrizedSubspace axisDirection) :
    C0Seq.monotonePolar (assembledSeed z v) ⊆ parametrizedSubspace axisDirection := by
  apply polar_subset_axisCarrier_of_seedPoint_mem
  exact seedPoint_mem_assembledSeed z v

/-- The ambient difference pairing of two first-axis carrier points is nonnegative when
their negative-coordinate distance is at most their absolute positive-coordinate difference. -/
theorem axis_quadraticPairing_sub_nonneg_of_norm_le_abs (a b : parametrizedSubspace axisDirection)
    (h : ‖negativeCoordinate axisDirection seed_axis_ne_zero a -
      negativeCoordinate axisDirection seed_axis_ne_zero b‖ ≤
      |positiveCoordinate axisDirection seed_axis_ne_zero a -
        positiveCoordinate axisDirection seed_axis_ne_zero b|) :
    0 ≤ C0Seq.quadraticPairing ((a : C0Seq × L1Seq) - (b : C0Seq × L1Seq)) := by
  rw [← Submodule.coe_sub, quadraticIdentity axisDirection seed_axis_ne_zero, map_sub, map_sub]
  have hs := (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mpr h
  rw [sq_abs] at hs
  linarith

/-- The assembled seed is monotone when the positive coordinates of `z` and `v` are
zero and one, respectively, and both negative-coordinate norms are at most `1 / 64`.
The pair comparisons cover the affine half-line, scheduled points, and anchor. -/
theorem assembledSeed_isMonotone (z v : parametrizedSubspace axisDirection)
    (hzP : positiveCoordinate axisDirection seed_axis_ne_zero z = 0)
    (hvP : positiveCoordinate axisDirection seed_axis_ne_zero v = 1)
    (hzN : ‖negativeCoordinate axisDirection seed_axis_ne_zero z‖ ≤ 1 / 64)
    (hvN : ‖negativeCoordinate axisDirection seed_axis_ne_zero v‖ ≤ 1 / 64) :
    C0Seq.coordinateDualPairing.IsMonotone (assembledSeed z v) := by
  have hhalf (p q : ℝ) : 0 ≤ C0Seq.quadraticPairing
      (((z + p • v : parametrizedSubspace axisDirection) : C0Seq × L1Seq) -
        (z + q • v : parametrizedSubspace axisDirection)) := by
    apply axis_quadraticPairing_sub_nonneg_of_norm_le_abs
    simpa only [map_add, map_smul, hzP, hvP, smul_eq_mul, mul_one, zero_add] using
      norm_negativeCoordinate_halfLine_sub_halfLine_le z v hvN p q
  have hhd (p : ℝ) (hp : p ≤ 1 / 2) (n : ℕ) : 0 ≤ C0Seq.quadraticPairing
      (((z + p • v : parametrizedSubspace axisDirection) : C0Seq × L1Seq) - seedPoint n) := by
    apply axis_quadraticPairing_sub_nonneg_of_norm_le_abs
    simpa only [map_add, map_smul, hzP, hvP, smul_eq_mul, mul_one, zero_add,
      positiveCoordinate_seedPoint] using
      norm_negativeCoordinate_halfLine_sub_seedPoint_le z v hzN hvN p hp n
  have hha (p : ℝ) (hp : p ≤ 1 / 2) : 0 ≤ C0Seq.quadraticPairing
      (((z + p • v : parametrizedSubspace axisDirection) : C0Seq × L1Seq) -
        ((2 : ℝ) • v : parametrizedSubspace axisDirection)) := by
    apply axis_quadraticPairing_sub_nonneg_of_norm_le_abs
    simpa only [map_add, map_smul, hzP, hvP, smul_eq_mul, mul_one, zero_add] using
      norm_negativeCoordinate_halfLine_sub_two_smul_le z v hzN hvN p hp
  have hda (n : ℕ) : 0 ≤ C0Seq.quadraticPairing
      ((seedPoint n : C0Seq × L1Seq) - ((2 : ℝ) • v : parametrizedSubspace axisDirection)) := by
    apply axis_quadraticPairing_sub_nonneg_of_norm_le_abs
    simpa only [map_smul, hvP, smul_eq_mul, mul_one, positiveCoordinate_seedPoint] using
      norm_negativeCoordinate_seedPoint_sub_two_smul_le v hvN n
  apply (C0Seq.coordinateDualPairing.isMonotone_iff_subset_polar _).2
  intro a ha
  rw [C0Seq.coordinateDualPairing.mem_monotonePolar]
  intro b hb
  rw [← C0Seq.quadraticPairing_eq_coordinateQuadratic]
  rcases ha with ⟨p, hp, rfl⟩ | ⟨i, rfl⟩ | rfl
  · rcases hb with ⟨q, hq, rfl⟩ | ⟨j, rfl⟩ | rfl
    · exact hhalf p q
    · exact hhd p hp j
    · exact hha p hp
  · rcases hb with ⟨q, hq, rfl⟩ | ⟨j, rfl⟩ | rfl
    · rw [C0Seq.quadraticPairing.map_sub]
      exact hhd q hq i
    · exact quadraticPairing_seedPoint_sub_nonneg i j
    · exact hda i
  · rcases hb with ⟨q, hq, rfl⟩ | ⟨j, rfl⟩ | rfl
    · rw [C0Seq.quadraticPairing.map_sub]
      exact hha q hq
    · rw [C0Seq.quadraticPairing.map_sub]
      exact hda j
    · simp

/-- With base and direction positive coordinates zero and one, a carrier point in the
seed polar with positive coordinate at most one half lies on the affine half-line
at that coordinate, by comparison with the half-line point of the same coordinate. -/
theorem assembledSeed_polar_left_rigidity (z v w : parametrizedSubspace axisDirection)
    (hzP : positiveCoordinate axisDirection seed_axis_ne_zero z = 0)
    (hvP : positiveCoordinate axisDirection seed_axis_ne_zero v = 1)
    (hw : (w : C0Seq × L1Seq) ∈ C0Seq.monotonePolar (assembledSeed z v))
    (hp : positiveCoordinate axisDirection seed_axis_ne_zero w ≤ 1 / 2) :
    w = z + positiveCoordinate axisDirection seed_axis_ne_zero w • v := by
  let p := positiveCoordinate axisDirection seed_axis_ne_zero w
  have hmem : ((z + p • v : parametrizedSubspace axisDirection) : C0Seq × L1Seq) ∈
      assembledSeed z v := Or.inl ⟨p, hp, rfl⟩
  have hquad := (C0Seq.mem_monotonePolar _ _).mp hw _ hmem
  have hsame : positiveCoordinate axisDirection seed_axis_ne_zero w =
      positiveCoordinate axisDirection seed_axis_ne_zero (z + p • v) := by
    rw [map_add, map_smul, hzP, hvP]
    simp only [smul_eq_mul, mul_one, zero_add, p]
  have hN := negativeCoordinate_eq_of_same_positive_of_nonneg axisDirection seed_axis_ne_zero
    w (z + p • v) hsame hquad
  have hzero : negativeCoordinate axisDirection seed_axis_ne_zero (w - (z + p • v)) = 0 := by
    rw [map_sub, hN, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_negativeCoordinate_eq_zero _ _ _ hzero)

/-- For a base and direction with positive coordinates zero and one and negative-coordinate
norms at most `1 / 64`, a negative pairing at the affine point `z + p • v` implies
`|p| < 1 / 63`. -/
theorem abs_parameter_lt_of_axis_halfLine_energy_neg (z v : parametrizedSubspace axisDirection)
    (hzP : positiveCoordinate axisDirection seed_axis_ne_zero z = 0)
    (hvP : positiveCoordinate axisDirection seed_axis_ne_zero v = 1)
    (hzN : ‖negativeCoordinate axisDirection seed_axis_ne_zero z‖ ≤ 1 / 64)
    (hvN : ‖negativeCoordinate axisDirection seed_axis_ne_zero v‖ ≤ 1 / 64)
    (p : ℝ) (hneg : C0Seq.quadraticPairing
      (z + p • v : parametrizedSubspace axisDirection) < 0) : |p| < 1 / 63 := by
  rw [quadraticIdentity axisDirection seed_axis_ne_zero, map_add, map_smul, hzP, hvP] at hneg
  simp only [smul_eq_mul, mul_one, zero_add] at hneg
  have hsq : p ^ 2 < ‖negativeCoordinate axisDirection seed_axis_ne_zero (z + p • v)‖ ^ 2 := by
    linarith
  have hab : |p| < ‖negativeCoordinate axisDirection seed_axis_ne_zero (z + p • v)‖ := by
    have hs : |p| ^ 2 < ‖negativeCoordinate axisDirection seed_axis_ne_zero (z + p • v)‖ ^ 2 := by
      simpa only [sq_abs] using hsq
    exact (sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hs
  rw [map_add, map_smul] at hab
  have ht := norm_add_le (negativeCoordinate axisDirection seed_axis_ne_zero z)
    (p • negativeCoordinate axisDirection seed_axis_ne_zero v)
  rw [norm_smul, Real.norm_eq_abs] at ht
  have hm := mul_le_mul_of_nonneg_left hvN (abs_nonneg p)
  nlinarith

/-- Under the normalized positive coordinates and the negative-coordinate bounds
of `1 / 64`, a base primal norm at least `64` and a direction primal norm at most
`5` give nonnegative pairing for every assembled-seed polar point with primal norm
strictly below `16`. -/
theorem assembledSeed_polar_local_nonneg (z v : parametrizedSubspace axisDirection)
    (hzP : positiveCoordinate axisDirection seed_axis_ne_zero z = 0)
    (hvP : positiveCoordinate axisDirection seed_axis_ne_zero v = 1)
    (hzN : ‖negativeCoordinate axisDirection seed_axis_ne_zero z‖ ≤ 1 / 64)
    (hvN : ‖negativeCoordinate axisDirection seed_axis_ne_zero v‖ ≤ 1 / 64)
    (hzX : 64 ≤ ‖(z : C0Seq × L1Seq).1‖)
    (hvX : ‖(v : C0Seq × L1Seq).1‖ ≤ 5)
    (w : C0Seq × L1Seq) (hw : w ∈ C0Seq.monotonePolar (assembledSeed z v))
    (hx : ‖w.1‖ < 16) : 0 ≤ C0Seq.quadraticPairing w := by
  let wC : parametrizedSubspace axisDirection := ⟨w, assembledSeed_polar_subset_carrier z v hw⟩
  have hcompat (n : ℕ) : 0 ≤ C0Seq.quadraticPairing
      (w - (seedPoint n : C0Seq × L1Seq)) :=
    (C0Seq.mem_monotonePolar _ _).mp hw _ (seedPoint_mem_assembledSeed z v n)
  have henergy := seedPoint_polar_energy_lower_bound wC hcompat
  by_contra hnot
  have hneg : C0Seq.quadraticPairing w < 0 := lt_of_not_ge hnot
  have hp : positiveCoordinate axisDirection seed_axis_ne_zero wC ≤ 1 / 2 := by
    change 2 * positiveCoordinate axisDirection seed_axis_ne_zero wC - 1 ≤
      C0Seq.quadraticPairing w at henergy
    linarith
  have heq := assembledSeed_polar_left_rigidity z v wC hzP hvP hw hp
  let p := positiveCoordinate axisDirection seed_axis_ne_zero wC
  have hn : C0Seq.quadraticPairing (z + p • v : parametrizedSubspace axisDirection) < 0 := by
    rw [← heq]
    exact hneg
  have hab := abs_parameter_lt_of_axis_halfLine_energy_neg z v hzP hvP hzN hvN p hn
  have heqX : w.1 = (z : C0Seq × L1Seq).1 + p • (v : C0Seq × L1Seq).1 :=
    congrArg (fun a : parametrizedSubspace axisDirection ↦ (a : C0Seq × L1Seq).1) heq
  have ht := norm_sub_le w.1 (p • (v : C0Seq × L1Seq).1)
  have hsub : w.1 - p • (v : C0Seq × L1Seq).1 = (z : C0Seq × L1Seq).1 := by
    rw [heqX]
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs] at ht
  have hm := mul_le_mul_of_nonneg_left hvX (abs_nonneg p)
  nlinarith

end Lorentz
