/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Meridian coordinates on the unit sphere

A longitude selects a meridian of the unit sphere in `ℝ³`, and a signed latitude
parametrizes the full circle along that meridian. The coordinate functions are
measurable and reconstruct every sphere point. They recover the original angles
in the interior of the parameter ranges away from the poles.

Adding a radius gives the chart
`(r, θ, φ) ↦ (r cos θ cos φ, r sin θ cos φ, r sin φ)`. The chart is injective on
the interior parameter box away from the poles, and its Fréchet derivative has
Jacobian determinant `r² cos φ`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed. (2020),
  Chapter 8.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace EuclideanSphere

noncomputable section

/-- The unit sphere in `ℝ^3` is nonempty. -/
instance instNonemptyUnitSphereThree : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let h : (Metric.sphere (0 : (EuclideanSpace ℝ (Fin 3))) (1 : ℝ)).Nonempty ↔ 0 ≤ (1 : ℝ) :=
    NormedSpace.sphere_nonempty
  exact h.2 zero_le_one |>.to_subtype

/-- The unit-sphere parametrization by a meridian angle `θ` and a signed angle `φ` along the full
meridian. The ranges `[0, π)` and `[-π, π)` select a meridian and traverse it once. -/
def ofLongitudeLatitude (θ φ : ℝ) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨WithLp.toLp 2
      (fun i : Fin 3 ↦
        if i = 0 then Real.cos θ * Real.cos φ
        else if i = 1 then Real.sin θ * Real.cos φ
        else Real.sin φ),
    by
      rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, pow_two]
      nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ]⟩

/-- The meridian longitude of a unit-sphere point is the argument of its equatorial projection,
shifted by `π` when negative. It records the meridian modulo reversal in the equatorial plane. -/
noncomputable def meridianLongitude (x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : ℝ :=
  let θ := Complex.arg (x.1 0 + x.1 1 * Complex.I)
  if θ < 0 then θ + Real.pi else θ

/-- The signed latitude along the meridian selected by `meridianLongitude` is the principal
argument of the meridian projection and vertical coordinate. -/
noncomputable def meridianLatitude (x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : ℝ :=
  let θ := meridianLongitude x
  Complex.arg ((x.1 0 * Real.cos θ + x.1 1 * Real.sin θ) + x.1 2 * Complex.I)

/-- The longitude branch only flips the planar cosine by a sign. -/
private theorem meridianLongitude_norm_mul_cos (x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    let z : ℂ := x.1 0 + x.1 1 * Complex.I
    let α : ℝ := Complex.arg z
    ‖z‖ * Real.cos (meridianLongitude x) = if α < 0 then -x.1 0 else x.1 0 := by
  -- Proof comment: the only effect of the longitude normalization is the extra `π` on the
  -- negative-argument branch, and `cos (θ + π) = - cos θ`.
  dsimp
  by_cases hα : Complex.arg (x.1 0 + x.1 1 * Complex.I) < 0
  · rw [meridianLongitude, ite_eq_left hα, Real.cos_add_pi]
    simpa [hα] using Complex.norm_mul_cos_arg (x.1 0 + x.1 1 * Complex.I)
  · rw [meridianLongitude, ite_eq_right hα]
    simpa [hα] using Complex.norm_mul_cos_arg (x.1 0 + x.1 1 * Complex.I)

/-- The longitude branch only flips the planar sine by a sign. -/
private theorem meridianLongitude_norm_mul_sin (x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    let z : ℂ := x.1 0 + x.1 1 * Complex.I
    let α : ℝ := Complex.arg z
    ‖z‖ * Real.sin (meridianLongitude x) = if α < 0 then -x.1 1 else x.1 1 := by
  -- Proof comment: the sine term behaves exactly like the cosine term because the branch adds the
  -- same `π`, and `sin (θ + π) = - sin θ`.
  dsimp
  by_cases hα : Complex.arg (x.1 0 + x.1 1 * Complex.I) < 0
  · rw [meridianLongitude, ite_eq_left hα, Real.sin_add_pi]
    simpa [hα] using Complex.norm_mul_sin_arg (x.1 0 + x.1 1 * Complex.I)
  · rw [meridianLongitude, ite_eq_right hα]
    simpa [hα] using Complex.norm_mul_sin_arg (x.1 0 + x.1 1 * Complex.I)

/-- The longitude-normalized meridian projection equals the signed
planar norm. -/
private theorem meridianProjection_eq_signed_norm (x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    let z : ℂ := x.1 0 + x.1 1 * Complex.I
    let α : ℝ := Complex.arg z
    x.1 0 * Real.cos (meridianLongitude x) + x.1 1 * Real.sin (meridianLongitude x) =
      if α < 0 then -‖z‖ else ‖z‖ := by
  -- Proof comment: rewrite the first two coordinates in polar form and then use
  -- `cos (α - θ) = cos α cos θ + sin α sin θ`; the normalized longitude is either `α` or `α + π`.
  dsimp
  let z : ℂ := x.1 0 + x.1 1 * Complex.I
  let α : ℝ := Complex.arg z
  have hx0 : x.1 0 = ‖z‖ * Real.cos α := by
    simpa [z, α] using (Complex.norm_mul_cos_arg z).symm
  have hx1 : x.1 1 = ‖z‖ * Real.sin α := by
    simpa [z, α] using (Complex.norm_mul_sin_arg z).symm
  have hz :
      ((‖z‖ * Real.cos α : ℝ) : ℂ) + (‖z‖ * Real.sin α : ℝ) * Complex.I = z := by
    simpa [z, α, mul_add, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc]
      using (Complex.norm_mul_cos_add_sin_mul_I z)
  have hznorm :
      ‖((↑(‖z‖ * Real.cos α) : ℂ) + (↑(‖z‖ * Real.sin α) : ℂ) * Complex.I)‖ = ‖z‖ := by
    simpa using congrArg norm hz
  by_cases hα : α < 0
  · rw [meridianLongitude, show Complex.arg (x.1 0 + x.1 1 * Complex.I) = α by rfl, ite_eq_left hα,
      hx0, hx1, ite_eq_left hα]
    calc
      ‖z‖ * Real.cos α * Real.cos (α + Real.pi) +
          ‖z‖ * Real.sin α * Real.sin (α + Real.pi)
          = ‖z‖ * (Real.cos α * Real.cos (α + Real.pi) +
              Real.sin α * Real.sin (α + Real.pi)) := by ring
      _ = ‖z‖ * Real.cos (α - (α + Real.pi)) := by rw [← Real.cos_sub]
      _ = -‖z‖ := by simp
      _ = -‖((↑(‖z‖ * Real.cos α) : ℂ) + (↑(‖z‖ * Real.sin α) : ℂ) * Complex.I)‖ := by
        rw [hznorm]
  · rw [meridianLongitude, show Complex.arg (x.1 0 + x.1 1 * Complex.I) = α by rfl, ite_eq_right hα,
      hx0, hx1, ite_eq_right hα]
    calc
      ‖z‖ * Real.cos α * Real.cos α + ‖z‖ * Real.sin α * Real.sin α
          = ‖z‖ * (Real.cos α * Real.cos α + Real.sin α * Real.sin α) := by ring
      _ = ‖z‖ * (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
      _ = ‖z‖ := by rw [Real.sin_sq_add_cos_sq]; ring
      _ = ‖((↑(‖z‖ * Real.cos α) : ℂ) + (↑(‖z‖ * Real.sin α) : ℂ) * Complex.I)‖ := by
        rw [hznorm]

/-- The signed meridian complex built from the longitude branch and the
vertical coordinate has norm `1` on the unit sphere. -/
private theorem signedMeridianComplex_norm_one (x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    let z : ℂ := x.1 0 + x.1 1 * Complex.I
    let α : ℝ := Complex.arg z
    ‖((((if α < 0 then -‖z‖ else ‖z‖ : ℝ) : ℂ) + x.1 2 * Complex.I))‖ = 1 := by
  -- Proof comment: convert sphere membership into the coordinate identity
  -- `x₀^2 + x₁^2 + x₂^2 = 1`, then compute the complex norm square directly.
  dsimp
  have hsphere : ‖(x : (EuclideanSpace ℝ (Fin 3)))‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm, sub_zero] using x.2
  have hsum : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have hnormsq : ‖(x : (EuclideanSpace ℝ (Fin 3)))‖ ^ 2 = 1 := by
      nlinarith [hsphere]
    have hcoords : ‖(x : (EuclideanSpace ℝ (Fin 3)))‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 := by
      simpa [Fin.sum_univ_three] using (EuclideanSpace.real_norm_sq_eq (x : (EuclideanSpace ℝ (Fin 3))))
    nlinarith
  let z : ℂ := x.1 0 + x.1 1 * Complex.I
  let α : ℝ := Complex.arg z
  let w : ℂ := (((if α < 0 then -‖z‖ else ‖z‖ : ℝ) : ℂ) + x.1 2 * Complex.I)
  have hzsq : ‖z‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
    calc
      ‖z‖ ^ 2 = Complex.normSq z := by rw [Complex.sq_norm]
      _ = x.1 0 ^ 2 + x.1 1 ^ 2 := by
        simp [z, Complex.normSq_apply, pow_two]
  have hwsq : ‖w‖ ^ 2 = 1 := by
    by_cases hα : α < 0
    · calc
        ‖w‖ ^ 2 = Complex.normSq w := by rw [Complex.sq_norm]
        _ = (-‖z‖) ^ 2 + x.1 2 ^ 2 := by
          simp [w, hα, Complex.normSq_apply, pow_two]
        _ = ‖z‖ ^ 2 + x.1 2 ^ 2 := by ring
        _ = 1 := by
          nlinarith [hzsq, hsum]
    · calc
        ‖w‖ ^ 2 = Complex.normSq w := by rw [Complex.sq_norm]
        _ = ‖z‖ ^ 2 + x.1 2 ^ 2 := by
          simp [w, hα, Complex.normSq_apply, pow_two]
        _ = 1 := by
          nlinarith [hzsq, hsum]
  have hw_nonneg : 0 ≤ ‖w‖ := norm_nonneg w
  nlinarith

/-- After rewriting the meridian projection into signed norm form, the
latitude is recovered from a single normalized complex number. -/
private theorem meridianLatitude_trig (x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    let z : ℂ := x.1 0 + x.1 1 * Complex.I
    let α : ℝ := Complex.arg z
    (Real.cos (meridianLatitude x) = if α < 0 then -‖z‖ else ‖z‖) ∧
      Real.sin (meridianLatitude x) = x.1 2 := by
  -- Proof comment: keep the latitude complex in one spelling `w`, rewrite its real part with the
  -- meridian projection lemma, and then read off cosine and sine from `Complex.arg w`.
  dsimp
  let z : ℂ := x.1 0 + x.1 1 * Complex.I
  let α : ℝ := Complex.arg z
  let w : ℂ := (((if α < 0 then -‖z‖ else ‖z‖ : ℝ) : ℂ) + x.1 2 * Complex.I)
  have hreal :
      x.1 0 * Real.cos (meridianLongitude x) +
          x.1 1 * Real.sin (meridianLongitude x) =
        if α < 0 then -‖z‖ else ‖z‖ := by
    simpa [z, α] using meridianProjection_eq_signed_norm x
  have hcomplex :
      (x.1 0 : ℂ) * Real.cos (meridianLongitude x) +
          (x.1 1 : ℂ) * Real.sin (meridianLongitude x) +
          x.1 2 * Complex.I = w := by
    calc
      (x.1 0 : ℂ) * Real.cos (meridianLongitude x) +
          (x.1 1 : ℂ) * Real.sin (meridianLongitude x) +
          x.1 2 * Complex.I
          =
        (((x.1 0 * Real.cos (meridianLongitude x) +
            x.1 1 * Real.sin (meridianLongitude x) : ℝ) : ℂ) +
            x.1 2 * Complex.I) := by
              simp [add_assoc]
      _ = w := by rw [hreal]
  have hlat : meridianLatitude x = Complex.arg w := by
    -- Proof comment: after the real-part rewrite, the latitude definition is exactly `Complex.arg w`.
    simpa [meridianLatitude, add_assoc] using congrArg Complex.arg hcomplex
  have hnorm : ‖w‖ = 1 := by
    simpa [w, z, α] using signedMeridianComplex_norm_one x
  constructor
  · have hcos : ‖w‖ * Real.cos (Complex.arg w) = if α < 0 then -‖z‖ else ‖z‖ := by
      simpa [w, Complex.add_re, Complex.mul_re, Complex.I_re] using Complex.norm_mul_cos_arg w
    rw [hlat]
    rw [hnorm, one_mul] at hcos
    simpa [z, α] using hcos
  · have hsin : ‖w‖ * Real.sin (Complex.arg w) = x.1 2 := by
      simpa [w, Complex.add_im, Complex.mul_im, Complex.I_im] using Complex.norm_mul_sin_arg w
    rw [hlat]
    rw [hnorm, one_mul] at hsin
    simpa [z, α] using hsin

/-- The meridian longitude and signed latitude reconstruct every point of the unit sphere. -/
theorem ofLongitudeLatitude_meridianCoordinates (x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ofLongitudeLatitude (meridianLongitude x) (meridianLatitude x) = x := by
  -- Apply argument reconstruction first to the equatorial projection and then to the signed
  -- meridian projection.
  let z : ℂ := x.1 0 + x.1 1 * Complex.I
  let α : ℝ := Complex.arg z
  have hlat := meridianLatitude_trig x
  have hlongCos := meridianLongitude_norm_mul_cos x
  have hlongSin := meridianLongitude_norm_mul_sin x
  dsimp [z, α] at hlat hlongCos hlongSin
  apply Subtype.ext
  ext i
  fin_cases i
  · -- Proof comment: combine the longitude cosine branch identity with the signed latitude cosine.
    simp [ofLongitudeLatitude]
    by_cases hα : Complex.arg (x.1 0 + x.1 1 * Complex.I) < 0
    · have hlatCos : Real.cos (meridianLatitude x) = -‖z‖ := by
        simpa [z, hα] using hlat.1
      have hlong : ‖z‖ * Real.cos (meridianLongitude x) = -x.1 0 := by
        simpa [z, hα] using hlongCos
      calc
        Real.cos (meridianLongitude x) * Real.cos (meridianLatitude x)
            = Real.cos (meridianLongitude x) * (-‖z‖) := by rw [hlatCos]
        _ = -(‖z‖ * Real.cos (meridianLongitude x)) := by ring
        _ = -(-x.1 0) := by rw [hlong]
        _ = x.1 0 := by ring
    · have hlatCos : Real.cos (meridianLatitude x) = ‖z‖ := by
        simpa [z, hα] using hlat.1
      have hlong : ‖z‖ * Real.cos (meridianLongitude x) = x.1 0 := by
        simpa [z, hα] using hlongCos
      calc
        Real.cos (meridianLongitude x) * Real.cos (meridianLatitude x)
            = Real.cos (meridianLongitude x) * ‖z‖ := by rw [hlatCos]
        _ = ‖z‖ * Real.cos (meridianLongitude x) := by ring
        _ = x.1 0 := by rw [hlong]
  · -- Proof comment: the second coordinate is identical, with sine in place of cosine.
    simp [ofLongitudeLatitude]
    by_cases hα : Complex.arg (x.1 0 + x.1 1 * Complex.I) < 0
    · have hlatCos : Real.cos (meridianLatitude x) = -‖z‖ := by
        simpa [z, hα] using hlat.1
      have hlong : ‖z‖ * Real.sin (meridianLongitude x) = -x.1 1 := by
        simpa [z, hα] using hlongSin
      calc
        Real.sin (meridianLongitude x) * Real.cos (meridianLatitude x)
            = Real.sin (meridianLongitude x) * (-‖z‖) := by rw [hlatCos]
        _ = -(‖z‖ * Real.sin (meridianLongitude x)) := by ring
        _ = -(-x.1 1) := by rw [hlong]
        _ = x.1 1 := by ring
    · have hlatCos : Real.cos (meridianLatitude x) = ‖z‖ := by
        simpa [z, hα] using hlat.1
      have hlong : ‖z‖ * Real.sin (meridianLongitude x) = x.1 1 := by
        simpa [z, hα] using hlongSin
      calc
        Real.sin (meridianLongitude x) * Real.cos (meridianLatitude x)
            = Real.sin (meridianLongitude x) * ‖z‖ := by rw [hlatCos]
        _ = ‖z‖ * Real.sin (meridianLongitude x) := by ring
        _ = x.1 1 := by rw [hlong]
  · -- Proof comment: the vertical coordinate is exactly the latitude sine.
    simpa [ofLongitudeLatitude] using hlat.2

/-- The meridian longitude lies in the closed interval `[0, π]`. -/
theorem meridianLongitude_mem_Icc (x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    meridianLongitude x ∈ Set.Icc 0 Real.pi := by
  -- Proof comment: the raw complex argument lies in `(-π, π]`; the longitude definition only
  -- shifts negative values by `π`, so the result lands in `[0, π]`.
  let θ : ℝ := Complex.arg (x.1 0 + x.1 1 * Complex.I)
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    simpa [θ] using Complex.arg_mem_Ioc (x.1 0 + x.1 1 * Complex.I)
  have hlong :
      meridianLongitude x = if θ < 0 then θ + Real.pi else θ := by
    simp [meridianLongitude, θ]
  by_cases hθ : θ < 0
  · constructor
    · rw [hlong]
      simp [hθ]
      have hlow : -Real.pi < θ := hθ_mem.1
      linarith
    · rw [hlong]
      simp [hθ]
      linarith
  · constructor
    · rw [hlong]
      simp [hθ]
      exact le_of_not_gt hθ
    · rw [hlong]
      simp [hθ]
      exact hθ_mem.2

/-- The signed meridian latitude lies in the closed interval `[-π, π]`. -/
theorem meridianLatitude_mem_Icc (x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    meridianLatitude x ∈ Set.Icc (-Real.pi) Real.pi := by
  -- Proof comment: the latitude is itself a raw complex argument, so it inherits the standard
  -- range `(-π, π]` from `Complex.arg`.
  unfold meridianLatitude
  constructor
  · exact le_of_lt <| Complex.neg_pi_lt_arg _
  · exact Complex.arg_le_pi _

/-- The cone chart with coordinates `(r, θ, φ)` sends
`(r, θ, φ)` to `r • ofLongitudeLatitude θ φ`. -/
def meridianConeMap (p : (EuclideanSpace ℝ (Fin 3))) : (EuclideanSpace ℝ (Fin 3)) :=
  p 0 • (ofLongitudeLatitude (p 1) (p 2) : (EuclideanSpace ℝ (Fin 3)))

/-- The equatorial complex coordinate of
`ofLongitudeLatitude θ φ` is `cos φ` times the standard unit-circle complex number at
angle `θ`. -/
private theorem ofLongitudeLatitude_equatorialComplex (θ φ : ℝ) :
    (((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 0 : ℂ) +
        ((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 1 : ℂ) * Complex.I) =
      (Real.cos φ : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) := by
  -- Proof comment: unfold the coordinate formula once and collect the real and imaginary parts of
  -- the equatorial projection into the standard `cos θ + sin θ * I` factor.
  simp [ofLongitudeLatitude, mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc]

/-- The negative-`cos φ` branch of the equatorial complex is the same
chart, rewritten with meridian angle `θ - π`. -/
private theorem ofLongitudeLatitude_equatorialComplex_sub_pi (θ φ : ℝ) :
    (((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 0 : ℂ) +
        ((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 1 : ℂ) * Complex.I) =
      (-Real.cos φ : ℂ) *
        (Real.cos (θ - Real.pi) + Real.sin (θ - Real.pi) * Complex.I) := by
  -- Proof comment: rewrite the equatorial factor using `cos (θ - π) = -cos θ` and
  -- `sin (θ - π) = -sin θ`, then move the minus sign onto the radial factor.
  calc
    (((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 0 : ℂ) +
        ((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 1 : ℂ) * Complex.I)
        = (Real.cos φ : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) := by
            rw [ofLongitudeLatitude_equatorialComplex]
    _ = (-Real.cos φ : ℂ) * (Real.cos (θ - Real.pi) + Real.sin (θ - Real.pi) * Complex.I) := by
          simp [Real.cos_sub, Real.sin_sub, mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc]

/-- Once the longitude is fixed to `θ`, the meridian complex reduces
to the standard `cos φ + sin φ * I` normal form. -/
private theorem ofLongitudeLatitude_meridianComplex (θ φ : ℝ) :
    ((((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 0 * Real.cos θ +
        (ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 1 * Real.sin θ : ℝ) : ℂ) +
      ((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 2 : ℂ) * Complex.I) =
        Real.cos φ + Real.sin φ * Complex.I := by
  -- Proof comment: the meridian real part is `cos φ (cos² θ + sin² θ)`, so the complex number is
  -- exactly the usual latitude complex.
  have hreal :
      (ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 0 * Real.cos θ +
          (ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 1 * Real.sin θ =
        Real.cos φ := by
    calc
      (ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 0 * Real.cos θ +
          (ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 1 * Real.sin θ
          = Real.cos φ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
              simp [ofLongitudeLatitude, pow_two, mul_assoc]
              ring
      _ = Real.cos φ := by
            rw [Real.sin_sq_add_cos_sq]
            ring
  calc
    ((((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 0 * Real.cos θ +
        (ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 1 * Real.sin θ : ℝ) : ℂ) +
      ((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 2 : ℂ) * Complex.I)
        = (((Real.cos φ : ℝ) : ℂ) + (Real.sin φ : ℂ) * Complex.I) := by
            rw [hreal]
            simp [ofLongitudeLatitude]
    _ = Real.cos φ + Real.sin φ * Complex.I := by
          simp

/-- The meridian coordinates of the parametrized point recover both angles when `0 < θ < π`, `-π <
φ < π`, and `cos φ ≠ 0`. -/
theorem meridianCoordinates_ofLongitudeLatitude_of_cos_ne_zero
    {θ φ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hcos : Real.cos φ ≠ 0) :
    meridianLongitude (ofLongitudeLatitude θ φ) = θ ∧
      meridianLatitude (ofLongitudeLatitude θ φ) = φ := by
  have hθIoc : θ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
  have hφIoc : φ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hφ.1, hφ.2.le⟩
  have hlong : meridianLongitude (ofLongitudeLatitude θ φ) = θ := by
    -- Proof comment: the sign of `cos φ` determines whether the raw argument is `θ` or `θ - π`.
    rcases lt_or_gt_of_ne hcos with hcosNeg | hcosPos
    · have hθSubIoc : θ - Real.pi ∈ Set.Ioc (-Real.pi) Real.pi := by
        constructor
        · linarith [hθ.1]
        · linarith [hθ.2, Real.pi_pos]
      have hnegCosPos : 0 < -Real.cos φ := by
        linarith
      have hsinPos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
      have hargNeg :
          Complex.arg (-(Real.cos θ + Real.sin θ * Complex.I)) = θ - Real.pi := by
        rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos]
        · simpa using Complex.arg_cos_add_sin_mul_I hθIoc
        · simpa [← Complex.ofReal_sin] using hsinPos
      have harg :
          Complex.arg
              ((((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 0 : ℂ) +
                ((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 1 : ℂ) * Complex.I)) =
            θ - Real.pi := by
        rw [ofLongitudeLatitude_equatorialComplex]
        have hrewrite :
            (Real.cos φ : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) =
              (-Real.cos φ : ℂ) * (-(Real.cos θ + Real.sin θ * Complex.I)) := by
          ring
        rw [hrewrite]
        simpa using
          (Complex.arg_real_mul (-(Real.cos θ + Real.sin θ * Complex.I)) hnegCosPos).trans hargNeg
      have hθSubNeg : θ - Real.pi < 0 := by
        linarith [hθ.2]
      unfold meridianLongitude
      rw [harg]
      simp [hθSubNeg]
    · have harg :
          Complex.arg
              ((((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 0 : ℂ) +
                ((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 1 : ℂ) * Complex.I)) =
            θ := by
        rw [ofLongitudeLatitude_equatorialComplex]
        simpa using Complex.arg_mul_cos_add_sin_mul_I hcosPos hθIoc
      have hθNonneg : ¬θ < 0 := by
        linarith [hθ.1]
      unfold meridianLongitude
      rw [harg]
      simp [hθNonneg]
  have hlat : meridianLatitude (ofLongitudeLatitude θ φ) = φ := by
    -- Proof comment: after the longitude is identified with `θ`, the latitude complex is already
    -- in the standard `cos φ + sin φ * I` form.
    have harg :
        Complex.arg
            ((((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 0 * Real.cos θ +
                (ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 1 * Real.sin θ : ℝ) : ℂ) +
              ((ofLongitudeLatitude θ φ : (EuclideanSpace ℝ (Fin 3))) 2 : ℂ) * Complex.I) = φ := by
      rw [ofLongitudeLatitude_meridianComplex]
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.arg_cos_add_sin_mul_I hφIoc
    unfold meridianLatitude
    simpa [hlong] using harg
  exact ⟨hlong, hlat⟩

/-- The cone chart is injective on the interior box away from the
poles, where the longitude coordinate is well defined. -/
theorem injOn_meridianConeMap :
    Set.InjOn meridianConeMap
      {p : (EuclideanSpace ℝ (Fin 3)) |
        p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
          p 1 ∈ Set.Ioo (0 : ℝ) Real.pi ∧
            p 2 ∈ Set.Ioo (-Real.pi) Real.pi ∧
              Real.cos (p 2) ≠ 0} := by
  intro p hp q hq hpq
  have hp0 : 0 < p 0 := hp.1.1
  have hq0 : 0 < q 0 := hq.1.1
  have hnormEarthPoint (u v : ℝ) : ‖(ofLongitudeLatitude u v : (EuclideanSpace ℝ (Fin 3)))‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm, sub_zero] using
      (ofLongitudeLatitude u v).2
  have hpNorm : ‖meridianConeMap p‖ = p 0 := by
    rw [meridianConeMap, norm_smul, hnormEarthPoint]
    simp [Real.norm_eq_abs, abs_of_pos hp0]
  have hqNorm : ‖meridianConeMap q‖ = q 0 := by
    rw [meridianConeMap, norm_smul, hnormEarthPoint]
    simp [Real.norm_eq_abs, abs_of_pos hq0]
  have hp0_eq : p 0 = q 0 := by
    have hnorm := congrArg norm hpq
    rw [hpNorm, hqNorm] at hnorm
    exact hnorm
  have hp0_ne : p 0 ≠ 0 := by
    linarith
  have hsphereEq :
      ofLongitudeLatitude (p 1) (p 2) =
        ofLongitudeLatitude (q 1) (q 2) := by
    apply Subtype.ext
    have hpq' :
        p 0 • (ofLongitudeLatitude (p 1) (p 2) : (EuclideanSpace ℝ (Fin 3))) =
          p 0 • (ofLongitudeLatitude (q 1) (q 2) : (EuclideanSpace ℝ (Fin 3))) := by
      simpa [meridianConeMap, hp0_eq] using hpq
    exact smul_right_injective (EuclideanSpace ℝ (Fin 3)) hp0_ne hpq'
  have hpCoords := meridianCoordinates_ofLongitudeLatitude_of_cos_ne_zero
    hp.2.1 hp.2.2.1 hp.2.2.2
  have hqCoords := meridianCoordinates_ofLongitudeLatitude_of_cos_ne_zero
    hq.2.1 hq.2.2.1 hq.2.2.2
  have hp1_eq : p 1 = q 1 := by
    have hlongEq := congrArg meridianLongitude hsphereEq
    simpa [hpCoords.1, hqCoords.1] using hlongEq
  have hp2_eq : p 2 = q 2 := by
    have hlatEq := congrArg meridianLatitude hsphereEq
    simpa [hpCoords.2, hqCoords.2] using hlatEq
  ext i
  fin_cases i
  · exact hp0_eq
  · exact hp1_eq
  · exact hp2_eq

/-- The canonical longitude coordinate is measurable. -/
theorem measurable_meridianLongitude : Measurable meridianLongitude := by
  -- Proof comment: the definition is a measurable `if` built from the measurable complex
  -- argument of the equatorial projection.
  classical
  let θ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ℝ := fun x ↦ Complex.arg (x.1 0 + x.1 1 * Complex.I)
  have hθ : Measurable θ := Complex.measurable_arg.comp <| by fun_prop
  have hθpi : Measurable fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ θ x + Real.pi := hθ.add measurable_const
  unfold meridianLongitude
  change Measurable (fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ if θ x < 0 then θ x + Real.pi else θ x)
  simpa using
    (Measurable.ite (measurableSet_lt hθ measurable_const) hθpi hθ)

/-- The canonical latitude coordinate is measurable. -/
theorem measurable_meridianLatitude : Measurable meridianLatitude := by
  -- Proof comment: once the longitude is measurable, the complex-valued meridian coordinate is
  -- measurable as well, so measurability follows from `Complex.arg`.
  let θ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ℝ := meridianLongitude
  have hθ : Measurable θ := measurable_meridianLongitude
  have hw :
      Measurable fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
        (x.1 0 : ℂ) * Complex.cos (θ x) + (x.1 1 : ℂ) * Complex.sin (θ x) + x.1 2 * Complex.I := by
    fun_prop
  -- Proof comment: rewrite the latitude definition into the exact complex-trigonometric normal
  -- form used by `hw`, then compose with `Complex.measurable_arg`.
  have hEq :
      meridianLatitude =
        fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
          Complex.arg
            ((x.1 0 : ℂ) * Complex.cos (θ x) + (x.1 1 : ℂ) * Complex.sin (θ x) +
              x.1 2 * Complex.I) := by
    funext x
    simp [meridianLatitude, θ, add_assoc, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hEq]
  simpa [Function.comp_def, add_assoc] using Complex.measurable_arg.comp hw

/-- The canonical coordinate pair is measurable as a map to `ℝ × ℝ`. -/
theorem measurable_meridianCoordinates :
    Measurable fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ (meridianLongitude x, meridianLatitude x) := by
  -- Proof comment: pair the already established coordinate-wise measurability facts.
  exact measurable_meridianLongitude.prodMk measurable_meridianLatitude

/-- The cone chart has the explicit Jacobian matrix expected from the
coordinate formula `(r, θ, φ) ↦ (r cos θ cos φ, r sin θ cos φ, r sin φ)`. -/
noncomputable def meridianConeJacobian (p : (EuclideanSpace ℝ (Fin 3))) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![
    Real.cos (p 1) * Real.cos (p 2), -p 0 * Real.sin (p 1) * Real.cos (p 2),
      -p 0 * Real.cos (p 1) * Real.sin (p 2);
    Real.sin (p 1) * Real.cos (p 2), p 0 * Real.cos (p 1) * Real.cos (p 2),
      -p 0 * Real.sin (p 1) * Real.sin (p 2);
    Real.sin (p 2), 0, p 0 * Real.cos (p 2)
  ]

/-- The determinant of the explicit cone-chart Jacobian matrix is
`r^2 cos φ`. -/
theorem det_meridianConeJacobian (p : (EuclideanSpace ℝ (Fin 3))) :
    (meridianConeJacobian p).det = (p 0) ^ 2 * Real.cos (p 2) := by
  -- Proof comment: expand the `3 × 3` determinant once, rewrite the two sine squares using
  -- `sin² + cos² = 1`, and finish by polynomial normalization.
  have hsin1 : Real.sin (p 1) ^ 2 = 1 - Real.cos (p 1) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (p 1)]
  have hsin2 : Real.sin (p 2) ^ 2 = 1 - Real.cos (p 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (p 2)]
  simp [meridianConeJacobian, Matrix.det_fin_three, pow_two]
  ring_nf
  rw [hsin1, hsin2]
  ring_nf

/-- The absolute Jacobian determinant of the cone chart is
`r^2 * |cos φ|`. -/
theorem abs_det_meridianConeJacobian (p : (EuclideanSpace ℝ (Fin 3))) :
    |(meridianConeJacobian p).det| = (p 0) ^ 2 * |Real.cos (p 2)| := by
  -- Proof comment: once the determinant is known, only the nonnegativity of `r^2` remains.
  rw [det_meridianConeJacobian]
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]

/-- The explicit Jacobian matrix differentiates the cone chart
`(r, θ, φ) ↦ r • ofLongitudeLatitude θ φ`. -/
theorem hasFDerivAt_meridianConeMap (p : (EuclideanSpace ℝ (Fin 3))) :
    HasFDerivAt meridianConeMap
      ((Matrix.toEuclideanLin (meridianConeJacobian p)).toContinuousLinearMap) p := by
  have hChart :
      meridianConeMap =
        fun q : (EuclideanSpace ℝ (Fin 3)) ↦
          WithLp.toLp 2
            (fun i : Fin 3 ↦
              if i = 0 then q 0 * Real.cos (q 1) * Real.cos (q 2)
              else if i = 1 then q 0 * Real.sin (q 1) * Real.cos (q 2)
              else q 0 * Real.sin (q 2)) := by
    funext q
    ext i
    fin_cases i <;> simp [meridianConeMap, ofLongitudeLatitude, mul_assoc]
  let e : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (Fin 3 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let coord : Fin 3 → (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ := fun i ↦
    PiLp.proj (p := (2 : ℝ≥0∞)) (𝕜 := ℝ) (β := fun _ : Fin 3 ↦ ℝ) i
  let rows : Fin 3 → (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ := fun i ↦
    if i = 0 then
      (Real.cos (p 1) * Real.cos (p 2)) • coord 0 +
        (-p 0 * Real.sin (p 1) * Real.cos (p 2)) • coord 1 +
          (-p 0 * Real.cos (p 1) * Real.sin (p 2)) • coord 2
    else if i = 1 then
      (Real.sin (p 1) * Real.cos (p 2)) • coord 0 +
        (p 0 * Real.cos (p 1) * Real.cos (p 2)) • coord 1 +
          (-p 0 * Real.sin (p 1) * Real.sin (p 2)) • coord 2
    else
      Real.sin (p 2) • coord 0 +
        (p 0 * Real.cos (p 2)) • coord 2
  have hDerivG :
      HasFDerivAt
        (fun q : (EuclideanSpace ℝ (Fin 3)) ↦
          fun i : Fin 3 ↦
            if i = 0 then q 0 * Real.cos (q 1) * Real.cos (q 2)
            else if i = 1 then q 0 * Real.sin (q 1) * Real.cos (q 2)
            else q 0 * Real.sin (q 2))
        (ContinuousLinearMap.pi rows) p := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · have hq0 : HasFDerivAt (fun q : (EuclideanSpace ℝ (Fin 3)) ↦ q 0) (coord 0) p := by
        simpa [coord] using
          (PiLp.hasFDerivAt_apply (p := (2 : ℝ≥0∞)) (𝕜 := ℝ)
            (E := fun _ : Fin 3 ↦ ℝ) p 0)
      have hq1 :
          HasFDerivAt (fun q : (EuclideanSpace ℝ (Fin 3)) ↦ Real.cos (q 1))
            ((-Real.sin (p 1)) • coord 1) p := by
        simpa [coord, Function.comp_def] using
          (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p
            (PiLp.hasFDerivAt_apply (p := (2 : ℝ≥0∞)) (𝕜 := ℝ)
              (E := fun _ : Fin 3 ↦ ℝ) p 1)
      have hq2 :
          HasFDerivAt (fun q : (EuclideanSpace ℝ (Fin 3)) ↦ Real.cos (q 2))
            ((-Real.sin (p 2)) • coord 2) p := by
        simpa [coord, Function.comp_def] using
          (Real.hasDerivAt_cos (p 2)).comp_hasFDerivAt p
            (PiLp.hasFDerivAt_apply (p := (2 : ℝ≥0∞)) (𝕜 := ℝ)
              (E := fun _ : Fin 3 ↦ ℝ) p 2)
      simpa [rows, Pi.mul_def, sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm, smul_smul, add_comm,
        add_left_comm, add_assoc] using
        (hq0.mul hq1).mul hq2
    · have hq0 : HasFDerivAt (fun q : (EuclideanSpace ℝ (Fin 3)) ↦ q 0) (coord 0) p := by
        simpa [coord] using
          (PiLp.hasFDerivAt_apply (p := (2 : ℝ≥0∞)) (𝕜 := ℝ)
            (E := fun _ : Fin 3 ↦ ℝ) p 0)
      have hq1 :
          HasFDerivAt (fun q : (EuclideanSpace ℝ (Fin 3)) ↦ Real.sin (q 1))
            (Real.cos (p 1) • coord 1) p := by
        simpa [coord, Function.comp_def] using
          (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p
            (PiLp.hasFDerivAt_apply (p := (2 : ℝ≥0∞)) (𝕜 := ℝ)
              (E := fun _ : Fin 3 ↦ ℝ) p 1)
      have hq2 :
          HasFDerivAt (fun q : (EuclideanSpace ℝ (Fin 3)) ↦ Real.cos (q 2))
            ((-Real.sin (p 2)) • coord 2) p := by
        simpa [coord, Function.comp_def] using
          (Real.hasDerivAt_cos (p 2)).comp_hasFDerivAt p
            (PiLp.hasFDerivAt_apply (p := (2 : ℝ≥0∞)) (𝕜 := ℝ)
              (E := fun _ : Fin 3 ↦ ℝ) p 2)
      simpa [rows, Pi.mul_def, sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm, smul_smul, add_comm,
        add_left_comm, add_assoc] using
        (hq0.mul hq1).mul hq2
    · have hq0 : HasFDerivAt (fun q : (EuclideanSpace ℝ (Fin 3)) ↦ q 0) (coord 0) p := by
        simpa [coord] using
          (PiLp.hasFDerivAt_apply (p := (2 : ℝ≥0∞)) (𝕜 := ℝ)
            (E := fun _ : Fin 3 ↦ ℝ) p 0)
      have hq2 :
          HasFDerivAt (fun q : (EuclideanSpace ℝ (Fin 3)) ↦ Real.sin (q 2))
            (Real.cos (p 2) • coord 2) p := by
        simpa [coord, Function.comp_def] using
          (Real.hasDerivAt_sin (p 2)).comp_hasFDerivAt p
            (PiLp.hasFDerivAt_apply (p := (2 : ℝ≥0∞)) (𝕜 := ℝ)
              (E := fun _ : Fin 3 ↦ ℝ) p 2)
      simpa [rows, Pi.mul_def, mul_assoc, mul_left_comm, mul_comm, smul_smul, add_comm, add_left_comm,
        add_assoc] using hq0.mul hq2
  have hDerivEq :
      (e.symm : (Fin 3 → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3))).comp (ContinuousLinearMap.pi rows) =
        ((Matrix.toEuclideanLin (meridianConeJacobian p)).toContinuousLinearMap) := by
    ext q i
    fin_cases i
    · change rows 0 q = ((Matrix.toEuclideanLin (meridianConeJacobian p) q).ofLp 0)
      have hcoord :
          ((Matrix.toEuclideanLin (meridianConeJacobian p) q).ofLp 0) =
            Matrix.mulVec (meridianConeJacobian p) q.ofLp 0 := by
        simpa using
          congrArg (fun x : Fin 3 → ℝ ↦ x 0)
            (Matrix.ofLp_toEuclideanLin_apply (meridianConeJacobian p) q)
      rw [hcoord]
      dsimp [rows, coord]
      simp [meridianConeJacobian, Matrix.mulVec, Fin.sum_univ_three, Matrix.vecHead,
        Matrix.vecTail]
      ring_nf
    · change rows 1 q = ((Matrix.toEuclideanLin (meridianConeJacobian p) q).ofLp 1)
      have hcoord :
          ((Matrix.toEuclideanLin (meridianConeJacobian p) q).ofLp 1) =
            Matrix.mulVec (meridianConeJacobian p) q.ofLp 1 := by
        simpa using
          congrArg (fun x : Fin 3 → ℝ ↦ x 1)
            (Matrix.ofLp_toEuclideanLin_apply (meridianConeJacobian p) q)
      rw [hcoord]
      dsimp [rows, coord]
      simp [meridianConeJacobian, Matrix.mulVec, Fin.sum_univ_three, Matrix.vecHead,
        Matrix.vecTail]
      ring_nf
    · change rows 2 q = ((Matrix.toEuclideanLin (meridianConeJacobian p) q).ofLp 2)
      have hcoord :
          ((Matrix.toEuclideanLin (meridianConeJacobian p) q).ofLp 2) =
            Matrix.mulVec (meridianConeJacobian p) q.ofLp 2 := by
        simpa using
          congrArg (fun x : Fin 3 → ℝ ↦ x 2)
            (Matrix.ofLp_toEuclideanLin_apply (meridianConeJacobian p) q)
      rw [hcoord]
      dsimp [rows, coord]
      simp [meridianConeJacobian, Matrix.mulVec, Fin.sum_univ_three, Matrix.vecHead,
        Matrix.vecTail]
  exact hChart ▸ hDerivEq ▸
    ((e.symm : (Fin 3 → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp p hDerivG)

/-- The derivative of the cone chart has determinant
`r^2 cos φ`, encoded by `meridianConeJacobian`. -/
theorem abs_det_toEuclideanLin_meridianConeJacobian (p : (EuclideanSpace ℝ (Fin 3))) :
    |(((Matrix.toEuclideanLin (meridianConeJacobian p)).toContinuousLinearMap).det)| =
      (p 0) ^ 2 * |Real.cos (p 2)| := by
  have hdet :
      (((Matrix.toEuclideanLin (meridianConeJacobian p)).toContinuousLinearMap).det) =
        (meridianConeJacobian p).det := by
    change LinearMap.det (Matrix.toEuclideanLin (meridianConeJacobian p)) =
      (meridianConeJacobian p).det
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
      (R := ℝ)]
    simpa using
      (LinearMap.det_toLin (PiLp.basisFun (2 : ℝ≥0∞) ℝ (Fin 3))
        (f := meridianConeJacobian p))
  rw [hdet, abs_det_meridianConeJacobian]

end

end EuclideanSphere
