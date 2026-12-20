/-
Source: https://github.com/wl-ma/MatDecompFormal
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, the contributors to this file, Zichen Wang, Wanli Ma
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Complex phase factors and periodicity

The phase factor is `z / ‖z‖` away from zero and `1` at zero. It is unitary
and recovers `z` when multiplied by the modulus. If `u ≠ 0` and
`exp (i u x) = exp (i θ)`, then `x` lies in the affine integer lattice with
offset `θ / u` and step `2π / u`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace Complex

/-- The scalar phase splits a complex number into phase times modulus, with phase `1` at zero. -/
noncomputable def phaseFactor (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / ‖z‖

/-- The principal argument gives the phase, including at the origin. -/
lemma phaseFactor_eq_exp_arg_mul_I (z : ℂ) : phaseFactor z = exp (z.arg * I) := by
  by_cases hz : z = 0
  · simp [phaseFactor, hz]
  rw [phaseFactor, ite_eq_right hz, div_eq_iff (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),
    mul_comm, norm_mul_exp_arg_mul_I]

lemma phaseFactor_eq_normalize {z : ℂ} (hz : z ≠ 0) :
    phaseFactor z = NormedSpace.normalize z := by
  rw [phaseFactor, ite_eq_right hz, NormedSpace.normalize, real_smul, ofReal_inv, div_eq_inv_mul]

lemma coe_exp_arg_eq_normalize {z : ℂ} (hz : z ≠ 0) :
    (Circle.exp z.arg : ℂ) = NormedSpace.normalize z := by
  rw [Circle.coe_exp, ← phaseFactor_eq_exp_arg_mul_I, phaseFactor_eq_normalize hz]

/-- The scalar phase of every complex number has norm one. -/
lemma phaseFactor_norm (z : ℂ) : ‖phaseFactor z‖ = 1 := by
  rw [phaseFactor_eq_exp_arg_mul_I, norm_exp_ofReal_mul_I]

/-- The phase of a complex number belongs to the scalar unitary group. -/
theorem phaseFactor_mem_unitary (z : ℂ) :
    phaseFactor z ∈ unitary ℂ := by
  rw [Unitary.mem_iff_star_mul_self, star_def, conj_mul', phaseFactor_norm, ofReal_one, one_pow]

/-- Multiplying the phase of a complex number by its modulus recovers the number. -/
theorem phaseFactor_mul_norm (z : ℂ) :
    phaseFactor z * ‖z‖ = z := by
  rw [phaseFactor_eq_exp_arg_mul_I, mul_comm, norm_mul_exp_arg_mul_I]

lemma exp_arg_mul_I_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : exp (z.arg * I) = z := by
  have hp := phaseFactor_mul_norm z
  simpa only [phaseFactor_eq_exp_arg_mul_I, h, ofReal_one, mul_one] using hp

/-- Circle-valued direction with the same choice at zero as the principal argument. -/
noncomputable def unitPhase (z : ℂ) : Circle :=
  ⟨phaseFactor z, mem_sphere_zero_iff_norm.mpr (phaseFactor_norm z)⟩

lemma coe_unitPhase (z : ℂ) : (unitPhase z : ℂ) = phaseFactor z := rfl

lemma unitPhase_eq_exp_arg (z : ℂ) : unitPhase z = Circle.exp z.arg :=
  Circle.ext (phaseFactor_eq_exp_arg_mul_I z)

lemma norm_smul_unitPhase (z : ℂ) : ‖z‖ • (unitPhase z : ℂ) = z := by
  rw [real_smul, mul_comm, coe_unitPhase, phaseFactor_mul_norm]

lemma exp_log_norm_mul_unitPhase {z : ℂ} (hz : z ≠ 0) :
    exp (Real.log ‖z‖) * (unitPhase z : ℂ) = z := by
  rw [← ofReal_exp, Real.exp_log (norm_pos_iff.mpr hz), ← real_smul, norm_smul_unitPhase]

@[simp] lemma unitPhase_coe (z : Circle) : unitPhase (z : ℂ) = z := by
  rw [unitPhase_eq_exp_arg]
  exact Circle.ext (exp_arg_mul_I_of_norm_eq_one z.norm_coe)

lemma unitPhase_smul_of_pos {r : ℝ} (hr : 0 < r) (z : ℂ) :
    unitPhase (r • z) = unitPhase z := by
  rw [real_smul, unitPhase_eq_exp_arg, arg_real_mul _ hr, ← unitPhase_eq_exp_arg]

/-- The principal polar coordinates are recovered from any positive-radius
representation with angle in the principal interval. -/
lemma norm_arg_eq_of_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (‖(r : ℂ) * exp (θ * I)‖, arg (r * exp (θ * I))) = (r, θ) := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr, norm_exp_ofReal_mul_I,
    mul_one, arg_real_mul _ hr, show arg (exp (θ * I)) = θ from Circle.arg_exp hθ.1 hθ.2]

lemma exp_mul_I_eq_exp_mul_I_iff {θ α : ℝ} :
    exp (θ * I) = exp (α * I) ↔ ∃ n : ℤ, θ = α + n * (2 * Real.pi) :=
  (Circle.coe_inj (x := Circle.exp θ) (y := Circle.exp α)).trans Circle.exp_eq_exp

/-- The conjugate phase times the phase itself is one. -/
lemma star_phaseFactor_mul_self (z : ℂ) : star (phaseFactor z) * phaseFactor z = 1 :=
  Unitary.star_mul_self_of_mem (phaseFactor_mem_unitary z)

/-- The conjugate phase times the original complex number is its modulus. -/
lemma star_phaseFactor_mul (z : ℂ) : star (phaseFactor z) * z = (‖z‖ : ℂ) := by
  calc
    _ = star (phaseFactor z) * (phaseFactor z * ‖z‖) := by rw [phaseFactor_mul_norm]
    _ = _ := by rw [← mul_assoc, star_phaseFactor_mul_self, one_mul]

/-- The scalar phase times the conjugate of the original number is its modulus. -/
lemma phaseFactor_mul_star (z : ℂ) : phaseFactor z * star z = (‖z‖ : ℂ) := by
  simpa using congrArg star (star_phaseFactor_mul z)

/-- The boundary phase in a Möbius transformation. -/
lemma exp_neg_two_arg_mul_I {z : ℂ} (hz : z ≠ 0) :
    exp (((-2 * arg z : ℝ) : ℂ) * I) = conj z / z := by
  have h : ((-2 * arg z : ℝ) : ℂ) * I = conj (arg z * I) - arg z * I := by
    simp only [ofReal_mul, ofReal_neg, ofReal_ofNat, map_mul, conj_ofReal, conj_I]
    ring
  rw [h, exp_sub, exp_conj, ← phaseFactor_eq_exp_arg_mul_I, phaseFactor, ite_eq_right hz,
    map_div₀, conj_ofReal]
  have hn := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  field_simp

/-- If `u ≠ 0` and the phases of `u * x` and `θ` agree, then `x` lies in the affine
integer lattice with offset `θ / u` and spacing `2 * π / u`. -/
lemma mem_affineIntLattice_of_exp_eq_phase {u x θ : ℝ} (hu : u ≠ 0)
    (h : Complex.exp (u * x * Complex.I) = Complex.exp (θ * Complex.I)) :
    x ∈ Set.range fun n : ℤ ↦ θ / u + (n : ℝ) * (2 * Real.pi / u) := by
  obtain ⟨n, him⟩ := exp_mul_I_eq_exp_mul_I_iff.mp (by simpa only [ofReal_mul] using h :
    exp (((u * x : ℝ) : ℂ) * I) = exp (θ * I))
  refine ⟨n, ?_⟩
  calc
    θ / u + (n : ℝ) * (2 * Real.pi / u) = (θ + (n : ℝ) * (2 * Real.pi)) / u := by
      rw [add_div, mul_div_assoc (n : ℝ)]
    _ = x := (eq_div_iff hu).2 ((mul_comm x u).trans him) |>.symm

end Complex
