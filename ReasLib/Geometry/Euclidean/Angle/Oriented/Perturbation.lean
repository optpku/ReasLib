/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
public import ReasLib.Analysis.Complex.PolarChord

/-!
# Perturbation bounds for oriented angles

In an oriented real inner product plane, if the norms of two vectors `v` and `w`
are bounded below by `ρ > 0`, the absolute value of the principal real
representative of their oriented angle is at most `π * ‖w - v‖ / ρ`. The proof
uses the polar form of the complex Kähler coordinate and a chord estimate.

The additive version takes `w = v + e`. In either form, a displacement bounded
by `K * ρ ^ 4` gives an angle bound of `π * K * ρ ^ 3`.
-/

public section

noncomputable section

universe u

namespace Orientation

/-- The Kähler coordinate is the polar point whose radius is the product of the vector norms
and whose argument is the oriented angle. -/
private lemma kahlerPolarDecomposition {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) (v w : V) :
    (((‖v‖ * ‖w‖ : ℝ) : ℂ) *
      Complex.exp ((o.oangle v w).toReal * Complex.I)) = o.kahler v w := by
  -- Replace the radial and angular data by the norm and argument of the Kähler coordinate.
  rw [← o.norm_kahler v w]
  simp only [oangle, Complex.arg_coe_angle_toReal_eq_arg,
    Complex.norm_mul_exp_arg_mul_I]

/-- The Kähler chord from a vector to itself has norm equal to the first norm times the
underlying vector displacement. -/
private lemma normKahlerSubSelf {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) (v w : V) :
    ‖o.kahler v w - o.kahler v v‖ = ‖v‖ * ‖w - v‖ := by
  -- Linearity in the second variable turns the complex chord into one Kähler coordinate.
  rw [← map_sub, o.norm_kahler]

/-- A common positive lower norm bound controls the real oriented angle between two vectors. -/
theorem abs_toReal_oangle_le {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) (v w : V) (rho : ℝ)
    (hrho : 0 < rho) (hv : rho ≤ ‖v‖) (hw : rho ≤ ‖w‖) :
    |(o.oangle v w).toReal| ≤ Real.pi * ‖w - v‖ / rho := by
  -- Both Kähler radii lie in the annulus with lower radius `‖v‖ * rho`.
  have hvPos : 0 < ‖v‖ := hrho.trans_le hv
  have hRadiusPos : 0 < ‖v‖ * rho := mul_pos hvPos hrho
  have hvwRadius : ‖v‖ * ‖w‖ ∈ Set.Icc (‖v‖ * rho) (‖v‖ * max ‖v‖ ‖w‖) := by
    constructor
    · exact mul_le_mul_of_nonneg_left hw (norm_nonneg v)
    · exact mul_le_mul_of_nonneg_left (le_max_right ‖v‖ ‖w‖) (norm_nonneg v)
  have hvvRadius : ‖v‖ ^ 2 ∈ Set.Icc (‖v‖ * rho) (‖v‖ * max ‖v‖ ‖w‖) := by
    rw [pow_two]
    constructor
    · exact mul_le_mul_of_nonneg_left hv (norm_nonneg v)
    · exact mul_le_mul_of_nonneg_left (le_max_left ‖v‖ ‖w‖) (norm_nonneg v)
  -- Apply the annular chord estimate to the Kähler point and the self-coordinate.
  have hPolar := Complex.polar_chord_lower_bound
    (θ₁ := (o.oangle v w).toReal) (θ₂ := 0) hRadiusPos.le hvwRadius.1 hvvRadius.1
  rw [sub_zero, Real.Angle.coe_toReal, kahlerPolarDecomposition, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_pow, ← o.kahler_apply_self v,
    normKahlerSubSelf] at hPolar
  -- Cancel the positive common factor `‖v‖` from the chord estimate.
  have hFactor :
      2 * (‖v‖ * rho) / Real.pi * |(o.oangle v w).toReal| =
        ‖v‖ * (2 * rho / Real.pi * |(o.oangle v w).toReal|) := by
    ring
  rw [hFactor] at hPolar
  have hAngle :
      2 * rho / Real.pi * |(o.oangle v w).toReal| ≤ ‖w - v‖ :=
    le_of_mul_le_mul_left hPolar hvPos
  -- Clear the positive factor `Real.pi` and weaken the factor-two estimate.
  have hScaled :
      2 * rho * |(o.oangle v w).toReal| ≤ Real.pi * ‖w - v‖ := by
    calc
      2 * rho * |(o.oangle v w).toReal| ≤ ‖w - v‖ * Real.pi := by
        apply (div_le_iff₀ Real.pi_pos).mp
        calc
          2 * rho * |(o.oangle v w).toReal| / Real.pi =
              2 * rho / Real.pi * |(o.oangle v w).toReal| := by ring
          _ ≤ ‖w - v‖ := hAngle
      _ = Real.pi * ‖w - v‖ := mul_comm _ _
  have hWeak : rho * |(o.oangle v w).toReal| ≤ Real.pi * ‖w - v‖ := by
    nlinarith [mul_nonneg hrho.le (abs_nonneg (o.oangle v w).toReal)]
  apply (le_div_iff₀ hrho).2
  simpa only [mul_comm] using hWeak

/-- Adding an error vector changes the real oriented angle by at most its relative size. -/
theorem abs_toReal_oangle_add_le {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) (v e : V) (rho : ℝ)
    (hrho : 0 < rho) (hv : rho ≤ ‖v‖) (hve : rho ≤ ‖v + e‖) :
    |(o.oangle v (v + e)).toReal| ≤ Real.pi * ‖e‖ / rho := by
  -- Specialize the common-bound estimate and normalize the additive displacement.
  simpa only [add_sub_cancel_left] using
    (abs_toReal_oangle_le o v (v + e) rho hrho hv hve)

/-- A common positive norm lower bound turns a vector perturbation estimate into
an oriented-angle bound scaled by the perturbation constant. -/
theorem abs_toReal_oangle_le_of_norm_perturbation
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) (v w : V) (rho K : ℝ)
    (hrho : 0 < rho) (hv : rho ≤ ‖v‖) (hw : rho ≤ ‖w‖)
    (hpert : ‖w - v‖ ≤ K) :
    |(o.oangle v w).toReal| ≤ Real.pi * K / rho := by
  calc
    |(o.oangle v w).toReal| ≤ Real.pi * ‖w - v‖ / rho :=
      abs_toReal_oangle_le o v w rho hrho hv hw
    _ ≤ Real.pi * K / rho := by
      apply (div_le_div_iff_of_pos_right hrho).2
      exact mul_le_mul_of_nonneg_left hpert (le_of_lt Real.pi_pos)

/-- A fourth-order vector perturbation yields a cubic oriented-angle bound. -/
theorem abs_toReal_oangle_le_of_cubic_perturbation
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) (v w : V) (rho K : ℝ)
    (hrho : 0 < rho) (hv : rho ≤ ‖v‖) (hw : rho ≤ ‖w‖)
    (hpert : ‖w - v‖ ≤ K * rho ^ 4) :
    |(o.oangle v w).toReal| ≤ Real.pi * K * rho ^ 3 := by
  calc
    |(o.oangle v w).toReal| ≤ Real.pi * ‖w - v‖ / rho :=
      abs_toReal_oangle_le o v w rho hrho hv hw
    _ ≤ Real.pi * (K * rho ^ 4) / rho := by
      apply (div_le_div_iff_of_pos_right hrho).2
      exact mul_le_mul_of_nonneg_left hpert (le_of_lt Real.pi_pos)
    _ = Real.pi * K * rho ^ 3 := by
      field_simp [ne_of_gt hrho]

/-- A fourth-order additive vector perturbation yields a cubic oriented-angle bound. -/
theorem abs_toReal_oangle_add_le_of_cubic_perturbation
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) (v e : V) (rho K : ℝ)
    (hrho : 0 < rho) (hv : rho ≤ ‖v‖) (hve : rho ≤ ‖v + e‖)
    (hpert : ‖e‖ ≤ K * rho ^ 4) :
    |(o.oangle v (v + e)).toReal| ≤ Real.pi * K * rho ^ 3 := by
  calc
    |(o.oangle v (v + e)).toReal| ≤ Real.pi * ‖e‖ / rho :=
      abs_toReal_oangle_add_le o v e rho hrho hv hve
    _ ≤ Real.pi * (K * rho ^ 4) / rho := by
      apply (div_le_div_iff_of_pos_right hrho).2
      exact mul_le_mul_of_nonneg_left hpert (le_of_lt Real.pi_pos)
    _ = Real.pi * K * rho ^ 3 := by
      field_simp [ne_of_gt hrho]

end Orientation
