/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.FunctionalAnalysis.SequenceSpace.RationalTimeOperator.Parametrization.LorentzCoordinates
public import ReasLib.FunctionalAnalysis.SequenceSpace.RationalTimeOperator.UnitDifference
public import ReasLib.FunctionalAnalysis.SequenceSpace.C0.DualPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-axis seeds with prescribed positive Lorentz coordinate
-/

public section

namespace Lorentz

/-- The singleton in `C0Seq` with value one at index `1`. -/
def axisDirection : C0Seq := c0Single 1 1

/-- The distinguished axis reads one at coordinate one and zero elsewhere. -/
theorem axisDirection_apply (n : ℕ) : axisDirection n = if n = 1 then 1 else 0 := by
  exact c0Single_apply 1 1 n

/-- The distinguished coordinate axis is nonzero. -/
theorem seed_axis_ne_zero : axisDirection ≠ 0 := by
  intro h
  have he := congrArg (fun x : C0Seq ↦ x 1) h
  simp [axisDirection_apply] at he

/-- The axis direction pairs with a unit difference at coordinate `1` as one
when the second coordinate is distinct. -/
theorem pairingL_axisDirection_unitDifference {r : ℕ} (hr : r ≠ 1) :
    C0Seq.pairingL axisDirection (unitDifference 1 r) = 1 := by
  rw [pairingL_unitDifference]
  simp [axisDirection_apply, hr]

/-- The fixed-positive seed base specialized to the first-axis direction. -/
noncomputable def axisSeedBase (a : L1Seq) (s : ℝ) :
    parametrizedSubspace axisDirection :=
  fixedPositivePoint a s

/-- Axis seed bases retain their prescribed positive coordinate. -/
theorem positiveCoordinate_axisSeedBase (hd : axisDirection ≠ 0) (a : L1Seq) (s : ℝ) :
    positiveCoordinate axisDirection hd (axisSeedBase a s) = s := by
  exact positiveCoordinate_fixedPositive axisDirection hd a s

/-- For a scaled unit difference away from coordinate one, the axis seed base
has zero scalar negative coordinate and retains the interval-coordinate image. -/
theorem negativeCoordinate_axisSeedBase
    (r : ℕ) (hr : r ≠ 1) (s : ℝ) :
    negativeCoordinate axisDirection seed_axis_ne_zero
        (axisSeedBase (s • unitDifference 1 r) s) =
      HilbertProd2.mk
        (L1Seq.intervalCoordinateOperator (s • unitDifference 1 r)) 0 := by
  simp only [axisSeedBase, negativeCoordinate_fixedPositive, map_smul,
    pairingL_axisDirection_unitDifference hr, smul_eq_mul, mul_one, sub_self]

/-- For a scaled unit difference, the negative-coordinate norm is the absolute
scale times the square root of the rational-time distance between the indices. -/
theorem norm_negativeCoordinate_axisSeedBase
    (r : ℕ) (hr : r ≠ 1) (s : ℝ) :
    ‖negativeCoordinate axisDirection seed_axis_ne_zero
        (axisSeedBase (s • unitDifference 1 r) s)‖ =
      |s| * Real.sqrt |rationalTime 1 - rationalTime r| := by
  simp only [negativeCoordinate_axisSeedBase r hr s, HilbertProd2.norm_mk_zero,
    map_smul, norm_smul, norm_intervalCoordinate_unitDifference, Real.norm_eq_abs]

/-- A scaled unit difference gives the parametrized point with raw parameter
equal to the prescribed positive coordinate. -/
theorem axisSeedBase_unitDifference_eq (r : ℕ) (hr : r ≠ 1) (s : ℝ) :
    axisSeedBase (s • unitDifference 1 r) s =
      parametrizedPoint axisDirection (s • unitDifference 1 r) s := by
  unfold axisSeedBase fixedPositivePoint
  rw [map_smul, pairingL_axisDirection_unitDifference hr]
  congr 1
  simp only [smul_eq_mul, mul_one]
  ring

/-- The primal component of an axis seed base is bounded independently of the
remote coordinate. -/
theorem norm_axisSeedBase_fst_le (r : ℕ) (hr : r ≠ 1) (s : ℝ) :
    ‖(axisSeedBase (s • unitDifference 1 r) s : C0Seq × L1Seq).1‖ ≤ 5 * |s| := by
  rw [axisSeedBase_unitDifference_eq r hr s, parametrizedPoint_apply,
    parametrization_apply]
  have ha : ‖s • unitDifference 1 r‖ ≤ |s| * 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_unitDifference_le_two 1 r) (abs_nonneg s)
  have hA := L1Seq.norm_positiveOperator_apply_le_two (s • unitDifference 1 r)
  have ht := norm_add_le (-L1Seq.positiveOperator (s • unitDifference 1 r))
    (s • axisDirection)
  simp only [norm_neg, norm_smul, Real.norm_eq_abs, axisDirection,
    norm_c0Single, abs_one, mul_one] at ht
  change ‖-L1Seq.positiveOperator (s • unitDifference 1 r) + s • axisDirection‖ ≤ _
  change ‖-L1Seq.positiveOperator (s • unitDifference 1 r) + s • axisDirection‖ ≤ _ at ht
  linarith

/-- The sum of the two ambient component norms of the axis seed base is bounded
by seven times the absolute scale, uniformly in the off-axis index. -/
theorem axisSeedBase_component_norms_le (r : ℕ) (hr : r ≠ 1) (s : ℝ) :
    ‖(axisSeedBase (s • unitDifference 1 r) s : C0Seq × L1Seq).1‖ +
      ‖(axisSeedBase (s • unitDifference 1 r) s : C0Seq × L1Seq).2‖ ≤ 7 * |s| := by
  have hx := norm_axisSeedBase_fst_le r hr s
  have hu : ‖(axisSeedBase (s • unitDifference 1 r) s : C0Seq × L1Seq).2‖ ≤
      2 * |s| := by
    rw [axisSeedBase_unitDifference_eq r hr s, parametrizedPoint_apply,
      parametrization_apply]
    change ‖s • unitDifference 1 r‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |s| * ‖unitDifference 1 r‖ ≤ |s| * 2 :=
        mul_le_mul_of_nonneg_left (norm_unitDifference_le_two 1 r) (abs_nonneg s)
      _ = 2 * |s| := mul_comm _ _
  linarith

/-- The symmetric pairing against an axis seed base is uniformly bounded for
all real scales of absolute value at most three halves. -/
theorem abs_symmetricForm_axisSeedBase_le (w : C0Seq × L1Seq)
    (r : ℕ) (hr : r ≠ 1) (s : ℝ) (hs : |s| ≤ 3 / 2) :
    |C0Seq.symmetricForm w (axisSeedBase (s • unitDifference 1 r) s)| ≤
      (21 / 2) * (‖w.1‖ + ‖w.2‖) := by
  let z : C0Seq × L1Seq := axisSeedBase (s • unitDifference 1 r) s
  have hz : ‖z.1‖ + ‖z.2‖ ≤ 21 / 2 := by
    have h := axisSeedBase_component_norms_le r hr s
    change ‖z.1‖ + ‖z.2‖ ≤ _ at h
    linarith
  have hfirst : |C0Seq.pairingL w.1 z.2| ≤ ‖w.1‖ * ‖z.2‖ := by
    simpa only [C0Seq.pairingL_apply] using C0Seq.abs_tsum_mul_le w.1 z.2
  have hsecond : |C0Seq.pairingL z.1 w.2| ≤ ‖z.1‖ * ‖w.2‖ := by
    simpa only [C0Seq.pairingL_apply] using C0Seq.abs_tsum_mul_le z.1 w.2
  have hformula : C0Seq.symmetricForm w z =
      C0Seq.pairingL w.1 z.2 + C0Seq.pairingL z.1 w.2 :=
    C0Seq.symmetricForm_apply w.1 z.1 w.2 z.2
  change |C0Seq.symmetricForm w z| ≤ _
  rw [hformula]
  have hwpos : 0 ≤ ‖w.1‖ + ‖w.2‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    |C0Seq.pairingL w.1 z.2 + C0Seq.pairingL z.1 w.2| ≤
        |C0Seq.pairingL w.1 z.2| + |C0Seq.pairingL z.1 w.2| := abs_add_le _ _
    _ ≤ ‖w.1‖ * ‖z.2‖ + ‖z.1‖ * ‖w.2‖ := add_le_add hfirst hsecond
    _ ≤ (‖w.1‖ + ‖w.2‖) * (‖z.1‖ + ‖z.2‖) := by
      nlinarith [mul_nonneg (norm_nonneg w.1) (norm_nonneg z.1),
        mul_nonneg (norm_nonneg w.2) (norm_nonneg z.2)]
    _ ≤ (‖w.1‖ + ‖w.2‖) * (21 / 2) := mul_le_mul_of_nonneg_left hz hwpos
    _ = (21 / 2) * (‖w.1‖ + ‖w.2‖) := mul_comm _ _

/-- If every residual coordinate other than one vanishes, the pair lies in the first-axis carrier. -/
theorem mem_axisCarrier_of_residual_zero (x : C0Seq) (u : L1Seq)
    (h : ∀ i, i ≠ 1 → (x + L1Seq.positiveOperator u) i = 0) :
    (x, u) ∈ parametrizedSubspace axisDirection := by
  apply (mk_mem_parametrizedSubspace_iff axisDirection x u).2
  rw [Submodule.mem_span_singleton]
  refine ⟨(x + L1Seq.positiveOperator u) 1, ?_⟩
  ext i
  by_cases hi : i = 1
  · subst i
    simp [ZeroAtInftyContinuousMap.smul_apply, axisDirection_apply]
  · simp [ZeroAtInftyContinuousMap.smul_apply, axisDirection_apply, hi, h i hi]

end Lorentz
