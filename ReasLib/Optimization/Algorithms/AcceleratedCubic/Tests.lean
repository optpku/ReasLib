/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic certificates from rational tangent points

The first test covers opposite vectors. On a common ray the nonincreasing
radius case is handled separately. In the other ordering, the difference of
the radii serves as the first variable of the homogeneous polynomial.
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic

/-- A homogeneous cubic is nonnegative when the tangent at a chosen
ratio leaves nonnegative coefficients. -/
private theorem tangent {U V W X y : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hy : 0 ≤ y)
    (hW : 0 ≤ W+3*U*y^2+2*V*y)
    (hX : 0 ≤ X-2*U*y^3-V*y^2)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ U*r^3 + V*r^2*s + W*r*s^2 + X*s^3 := by
  have h : 0 ≤ (r-y*s)^2 * (U*(r+2*y*s)+V*s) := by positivity
  linarith only [h,mul_nonneg hW (show 0 ≤ r*s^2 by positivity),mul_nonneg hX (pow_nonneg hs 3)]

/-- Sufficient rational tests for cubic estimates in the two directions.
The test lengths are affine in the two radii or in their difference. -/
def Test (β a b m n y v w z : ℝ) : Prop :=
  let U (x : ℝ) := 3*x - β*x^3 - 1 - a
  let V := 3*n - 3*β*m^2*n
  let W := 3*m - 3*β*m*n^2 - 3
  let X := 3*n - β*n^3 - 2 + b
  let B := 6*v + 3*w - 3*β*v^2*w - 3 - 3*a
  let C := 6*w - 3*β*v*w^2 - 3*a
  let D := b - a - β*w^3
  0 ≤ a ∧ a ≤ b ∧ β ≤ 1 ∧ 0 ≤ m ∧ 0 ≤ n ∧ 0 ≤ y ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ z ∧
  0 ≤ U m ∧ 0 ≤ V ∧ 0 ≤ W+3*U m*y^2+2*V*y ∧ 0 ≤ X-2*U m*y^3-V*y^2 ∧
  0 ≤ U v ∧ 0 ≤ B ∧ 0 ≤ C+3*U v*z^2+2*B*z ∧ 0 ≤ D-2*U v*z^3-B*z^2

theorem Test.step {β a b m n y v w z : ℝ} (cert : Test β a b m n y v w z) :
    RadialStep β a b := by
  obtain ⟨ha,hb,hβ,hm,hn,hy,hv,hw,hz,hu,hj,hk,hl,hp,hq,hd,he⟩ := cert
  constructor
  · intro r s hr hs
    refine ⟨m*r+n*s, by positivity,?_⟩
    linarith only [tangent hu hj hy hk hl hr hs]
  · intro r s hr hs
    rcases le_total r s with h|h
    · refine ⟨s-r,sub_nonneg.mpr h,?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hr h 2))]
      have ht := pow_nonneg (sub_nonneg.mpr h) 3
      have hi := mul_le_mul_of_nonneg_right hb (pow_nonneg hs 3)
      have hj' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h 3) ha
      linarith only [hi,hj',mul_le_mul_of_nonneg_right hβ ht,
        mul_nonneg hr (sq_nonneg (s-r))]
    · have ht := sub_nonneg.mpr h
      refine ⟨v*(r-s)+w*s, by positivity,?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs h 2))]
      linarith only [tangent hp hq hz hd he ht hs]

end AcceleratedCubic
