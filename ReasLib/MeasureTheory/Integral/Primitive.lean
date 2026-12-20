/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convexity and differentiation of interval primitives

The oriented interval integral of a nondecreasing real function
from any fixed basepoint is convex as a function of the upper
endpoint. Strict increase of the integrand gives strict convexity.
For a primitive based at zero, a nonnegative value of the integrand
at zero also gives monotonicity on the nonnegative ray.

For a locally Lebesgue integrable real function, the derivative
of its primitive from zero agrees almost everywhere with the
integrand.
-/

public section

namespace intervalIntegral

/-- When `y ≤ x`, the primitive of a monotone function satisfies the
ordered Jensen inequality for a weight `t ∈ [0, 1]` at the affine point `t * x + (1 - t) * y`. -/
private lemma primitive_jensen_le_of_le (ψ : ℝ → ℝ) (x y t : ℝ)
    (hψmono : Monotone ψ) (hyx : y ≤ x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ u in 0..(t * x + (1 - t) * y), ψ u ≤
      t * (∫ u in 0..x, ψ u) + (1 - t) * (∫ u in 0..y, ψ u) := by
  let z := t * x + (1 - t) * y
  have hyz : y ≤ z := by
    -- The Jensen point stays between the ordered endpoints.
    dsimp [z]
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hyx)]
  have hzx : z ≤ x := by
    -- The same affine combination also stays to the left of `x`.
    dsimp [z]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hyx)]
  have hz_int : IntervalIntegrable ψ MeasureTheory.volume 0 z := hψmono.intervalIntegrable
  have hy_int : IntervalIntegrable ψ MeasureTheory.volume 0 y := hψmono.intervalIntegrable
  have hyz_int : IntervalIntegrable ψ MeasureTheory.volume y z := hψmono.intervalIntegrable
  have hzx_int : IntervalIntegrable ψ MeasureTheory.volume z x := hψmono.intervalIntegrable
  -- Split both endpoint primitives at the intermediate point.
  have hx_split := (integral_add_adjacent_intervals hz_int hzx_int).symm
  have hz_split := (integral_add_adjacent_intervals hy_int hyz_int).symm
  have hy_split :
      ∫ u in 0..y, ψ u = (∫ u in 0..z, ψ u) - ∫ u in y..z, ψ u := by
    linarith [hz_split]
  have hzx_bound : (x - z) * ψ z ≤ ∫ u in z..x, ψ u := by
    -- Monotonicity bounds the right increment below by the constant value `ψ z`.
    have hconst_int :
        IntervalIntegrable (fun _ : ℝ ↦ ψ z) MeasureTheory.volume z x := intervalIntegrable_const
    have hmono :=
      intervalIntegral.integral_mono_on (a := z) (b := x) (f := fun _ : ℝ ↦ ψ z) (g := ψ)
        hzx hconst_int hzx_int (fun u hu ↦ hψmono hu.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hyz_bound : ∫ u in y..z, ψ u ≤ (z - y) * ψ z := by
    -- Monotonicity bounds the left increment above by the same constant value `ψ z`.
    have hconst_int :
        IntervalIntegrable (fun _ : ℝ ↦ ψ z) MeasureTheory.volume y z := intervalIntegrable_const
    have hmono :=
      intervalIntegral.integral_mono_on (a := y) (b := z) (f := ψ) (g := fun _ : ℝ ↦ ψ z)
        hyz hyz_int hconst_int (fun u hu ↦ hψmono hu.2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hxz_eq : x - z = (1 - t) * (x - y) := by
    -- These are the standard affine-combination distance identities.
    dsimp [z]
    ring
  have hzy_eq : z - y = t * (x - y) := by
    dsimp [z]
    ring
  -- The two increment bounds give the Jensen inequality after expanding the primitive at `z`.
  rw [hx_split, hy_split]
  have hright := mul_le_mul_of_nonneg_left hzx_bound ht0
  have hleft := mul_le_mul_of_nonneg_left hyz_bound (sub_nonneg.mpr ht1)
  have hbalance : t * ((x - z) * ψ z) = (1 - t) * ((z - y) * ψ z) := by
    rw [hxz_eq, hzy_eq]
    ring
  linarith only [hright, hleft, hbalance]

/-- The oriented primitive from zero of a monotone real function satisfies Jensen's
inequality at every pair of real endpoints and every weight in `[0, 1]`. -/
lemma primitive_jensen_le (ψ : ℝ → ℝ) (x y t : ℝ) (hψmono : Monotone ψ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ u in 0..(t * x + (1 - t) * y), ψ u ≤
      t * (∫ u in 0..x, ψ u) + (1 - t) * (∫ u in 0..y, ψ u) := by
  rcases le_total y x with hyx | hxy
  · -- In the ordered case, apply the previous interval comparison directly.
    exact primitive_jensen_le_of_le ψ x y t hψmono hyx ht0 ht1
  · -- Otherwise swap the endpoints and replace `t` by `1 - t`.
    have ht : 1 - (1 - t) = t := by ring
    simpa only [ht, add_comm]
      using primitive_jensen_le_of_le ψ y x (1 - t) hψmono hxy
        (sub_nonneg.mpr ht1) (by nlinarith)

/-- When `y < x`, the primitive of a strictly monotone function satisfies
the strict ordered Jensen inequality for a weight `t ∈ (0, 1)` at the affine point `t * x + (1 - t) * y`. -/
private lemma primitive_jensen_lt_of_lt (ψ : ℝ → ℝ) (x y t : ℝ)
    (hψstrict : StrictMono ψ) (hyx : y < x) (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ u in 0..(t * x + (1 - t) * y), ψ u <
      t * (∫ u in 0..x, ψ u) + (1 - t) * (∫ u in 0..y, ψ u) := by
  let z := t * x + (1 - t) * y
  have hyz : y < z := by
    -- The affine point lies strictly between the endpoints when `0 < t < 1`.
    dsimp [z]
    nlinarith [mul_pos ht0 (sub_pos.mpr hyx)]
  have hzx : z < x := by
    dsimp [z]
    nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hyx)]
  have hz_int : IntervalIntegrable ψ MeasureTheory.volume 0 z := hψstrict.monotone.intervalIntegrable
  have hy_int : IntervalIntegrable ψ MeasureTheory.volume 0 y := hψstrict.monotone.intervalIntegrable
  have hyz_int : IntervalIntegrable ψ MeasureTheory.volume y z := hψstrict.monotone.intervalIntegrable
  have hzx_int : IntervalIntegrable ψ MeasureTheory.volume z x := hψstrict.monotone.intervalIntegrable
  -- Split both endpoint primitives at the intermediate point.
  have hx_split := (integral_add_adjacent_intervals hz_int hzx_int).symm
  have hz_split := (integral_add_adjacent_intervals hy_int hyz_int).symm
  have hy_split :
      ∫ u in 0..y, ψ u = (∫ u in 0..z, ψ u) - ∫ u in y..z, ψ u := by
    linarith [hz_split]
  have hright_pos :
      0 < ∫ u in z..x, (ψ u - ψ z) := by
    -- Strict monotonicity makes the right-hand comparison gap pointwise positive.
    have hdiff_int :
        IntervalIntegrable (fun u : ℝ ↦ ψ u - ψ z) MeasureTheory.volume z x := by
      exact hzx_int.sub intervalIntegrable_const
    exact intervalIntegral.intervalIntegral_pos_of_pos_on hdiff_int
      (fun u hu ↦ sub_pos.mpr (hψstrict hu.1)) hzx
  have hleft_pos :
      0 < ∫ u in y..z, (ψ z - ψ u) := by
    -- The symmetric left-hand comparison gap is also strictly positive.
    have hconst_int :
        IntervalIntegrable (fun _ : ℝ ↦ ψ z) MeasureTheory.volume y z := intervalIntegrable_const
    have hdiff_int :
        IntervalIntegrable (fun u : ℝ ↦ ψ z - ψ u) MeasureTheory.volume y z := by
      exact hconst_int.sub hyz_int
    exact intervalIntegral.intervalIntegral_pos_of_pos_on hdiff_int
      (fun u hu ↦ sub_pos.mpr (hψstrict hu.2)) hyz
  have hright :
      (x - z) * ψ z < ∫ u in z..x, ψ u := by
    -- Expand the positive gap integral into the desired strict lower bound.
    have hconst_int :
        IntervalIntegrable (fun _ : ℝ ↦ ψ z) MeasureTheory.volume z x := intervalIntegrable_const
    have h := hright_pos
    rw [intervalIntegral.integral_sub hzx_int hconst_int,
      intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hleft :
      ∫ u in y..z, ψ u < (z - y) * ψ z := by
    -- Expand the positive left gap integral into the corresponding strict upper bound.
    have hconst_int :
        IntervalIntegrable (fun _ : ℝ ↦ ψ z) MeasureTheory.volume y z := intervalIntegrable_const
    have h := hleft_pos
    rw [intervalIntegral.integral_sub hconst_int hyz_int,
      intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hxz_eq : x - z = (1 - t) * (x - y) := by
    -- These identities convert the increment estimates into the strict Jensen gap.
    dsimp [z]
    ring
  have hzy_eq : z - y = t * (x - y) := by
    dsimp [z]
    ring
  rw [hx_split, hy_split]
  have hright' := mul_lt_mul_of_pos_left hright ht0
  have hleft' := mul_lt_mul_of_pos_left hleft (sub_pos.mpr ht1)
  have hbalance : t * ((x - z) * ψ z) = (1 - t) * ((z - y) * ψ z) := by
    rw [hxz_eq, hzy_eq]
    ring
  linarith only [hright', hleft', hbalance]

/-- The oriented primitive from zero of a strictly increasing real function satisfies the strict
Jensen inequality at distinct real endpoints and every weight in `(0, 1)`. -/
lemma primitive_jensen_lt (ψ : ℝ → ℝ) (x y t : ℝ) (hψstrict : StrictMono ψ)
    (hxy : x ≠ y) (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ u in 0..(t * x + (1 - t) * y), ψ u <
      t * (∫ u in 0..x, ψ u) + (1 - t) * (∫ u in 0..y, ψ u) := by
  rcases lt_or_gt_of_ne hxy with hxy_lt | hyx_lt
  · -- If `x < y`, swap the endpoints and replace `t` by `1 - t`.
    have ht : 1 - (1 - t) = t := by ring
    simpa only [ht, add_comm]
      using primitive_jensen_lt_of_lt ψ y x (1 - t) hψstrict hxy_lt
        (sub_pos.mpr ht1) (by nlinarith)
  · -- If `y < x`, apply the ordered strict inequality directly.
    exact primitive_jensen_lt_of_lt ψ x y t hψstrict hyx_lt ht0 ht1

/-- The oriented primitive from any real basepoint of a monotone real function satisfies Jensen's
inequality at every pair of real endpoints and every weight in `[0, 1]`. -/
theorem primitive_jensen_le_from (ψ : ℝ → ℝ) (α x y t : ℝ) (hψ : Monotone ψ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ u in α..(t * x + (1 - t) * y), ψ u ≤
      t * (∫ u in α..x, ψ u) + (1 - t) * (∫ u in α..y, ψ u) := by
  have hsplit (s : ℝ) :
      (∫ u in α..s, ψ u) = (∫ u in α..0, ψ u) + ∫ u in 0..s, ψ u :=
    (integral_add_adjacent_intervals hψ.intervalIntegrable hψ.intervalIntegrable).symm
  rw [hsplit (t * x + (1 - t) * y), hsplit x, hsplit y]
  nlinarith only [primitive_jensen_le ψ x y t hψ ht0 ht1]

/-- The oriented primitive from any real basepoint of a strictly increasing real function
satisfies strict Jensen's inequality at distinct real endpoints and every weight in `(0, 1)`. -/
theorem primitive_jensen_lt_from (ψ : ℝ → ℝ) (α x y t : ℝ) (hψ : StrictMono ψ)
    (hxy : x ≠ y) (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ u in α..(t * x + (1 - t) * y), ψ u <
      t * (∫ u in α..x, ψ u) + (1 - t) * (∫ u in α..y, ψ u) := by
  have hsplit (s : ℝ) :
      (∫ u in α..s, ψ u) = (∫ u in α..0, ψ u) + ∫ u in 0..s, ψ u :=
    (integral_add_adjacent_intervals hψ.monotone.intervalIntegrable
      hψ.monotone.intervalIntegrable).symm
  rw [hsplit (t * x + (1 - t) * y), hsplit x, hsplit y]
  nlinarith only [primitive_jensen_lt ψ x y t hψ hxy ht0 ht1]

/-- The primitive `s ↦ ∫ t in 0..s, ψ t` is monotone on `[0,+∞)` when
`ψ` is increasing and `ψ 0 ≥ 0`. -/
lemma monotoneOn_primitive_Ici_zero (ψ : ℝ → ℝ) (hψmono : Monotone ψ)
    (hψ0 : 0 ≤ ψ 0) :
    MonotoneOn (fun s : ℝ ↦ ∫ t in 0..s, ψ t) (Set.Ici 0) := by
  intro s hs t ht hst
  -- Split the larger primitive at `s` so the difference is the nonnegative increment on `s..t`.
  have hs_int : IntervalIntegrable ψ MeasureTheory.volume 0 s := hψmono.intervalIntegrable
  have ht_int : IntervalIntegrable ψ MeasureTheory.volume 0 t := hψmono.intervalIntegrable
  have hst_int : IntervalIntegrable ψ MeasureTheory.volume s t := hψmono.intervalIntegrable
  have hsplit_raw :=
    intervalIntegral.integral_interval_sub_left (a := 0) (b := t) (c := s) (f := ψ) ht_int hs_int
  have hsplit : ∫ u in 0..t, ψ u = (∫ u in 0..s, ψ u) + ∫ u in s..t, ψ u := by
    linarith [hsplit_raw]
  have hinc_nonneg : 0 ≤ ∫ u in s..t, ψ u := by
    -- Monotonicity pushes the lower bound `ψ 0 ≥ 0` across the whole interval `[s,t]`.
    exact intervalIntegral.integral_nonneg hst fun u hu ↦ by
      have hu0 : 0 ≤ u := le_trans hs hu.1
      exact le_trans hψ0 (hψmono hu0)
  linarith

/-- The primitive `s ↦ ∫ t in 0..s, ψ t` is strictly increasing on
`[0,+∞)` when `ψ` is strictly increasing and `ψ 0 ≥ 0`. -/
lemma strictMonoOn_primitive_Ici_zero (ψ : ℝ → ℝ) (hψstrict : StrictMono ψ)
    (hψ0 : 0 ≤ ψ 0) :
    StrictMonoOn (fun s : ℝ ↦ ∫ t in 0..s, ψ t) (Set.Ici 0) := by
  intro s hs t ht hst
  -- Split the larger primitive at `s`; the increment is strictly positive on a positive-length
  -- interval because strict monotonicity makes `ψ` positive away from `0`.
  have hs_int : IntervalIntegrable ψ MeasureTheory.volume 0 s := hψstrict.monotone.intervalIntegrable
  have ht_int : IntervalIntegrable ψ MeasureTheory.volume 0 t := hψstrict.monotone.intervalIntegrable
  have hst_int : IntervalIntegrable ψ MeasureTheory.volume s t := hψstrict.monotone.intervalIntegrable
  have hsplit_raw :=
    intervalIntegral.integral_interval_sub_left (a := 0) (b := t) (c := s) (f := ψ) ht_int hs_int
  have hsplit : ∫ u in 0..t, ψ u = (∫ u in 0..s, ψ u) + ∫ u in s..t, ψ u := by
    linarith [hsplit_raw]
  have hinc_pos : 0 < ∫ u in s..t, ψ u := by
    -- Every interior point `u ∈ (s,t)` satisfies `u > 0`, hence `ψ u > ψ 0 ≥ 0`.
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hst_int ?_ hst
    intro u hu
    have hu0 : 0 < u := lt_of_le_of_lt hs hu.1
    exact lt_of_le_of_lt hψ0 (hψstrict hu0)
  linarith

/-- The scalar primitive `s ↦ ∫ t in 0..s, ψ t` is convex on `ℝ` when
`ψ` is increasing. -/
lemma convexOn_univ_primitive (ψ : ℝ → ℝ) (hψmono : Monotone ψ) :
    ConvexOn ℝ Set.univ (fun s : ℝ ↦ ∫ t in 0..s, ψ t) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hba : 1 - a = b := by
    nlinarith
  simpa [smul_eq_mul, hba] using
    primitive_jensen_le ψ x y a hψmono ha (by nlinarith)

/-- The scalar primitive `s ↦ ∫ t in 0..s, ψ t` is strictly convex on
`ℝ` when `ψ` is strictly increasing. -/
lemma strictConvexOn_univ_primitive (ψ : ℝ → ℝ) (hψstrict : StrictMono ψ) :
    StrictConvexOn ℝ Set.univ (fun s : ℝ ↦ ∫ t in 0..s, ψ t) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hba : 1 - a = b := by
    nlinarith
  simpa [smul_eq_mul, hba] using
    primitive_jensen_lt ψ x y a hψstrict hxy ha (by nlinarith)

end intervalIntegral

namespace MeasureTheory

/-- The oriented primitive `x ↦ ∫ t in 0..x, f t` has derivative `f x` Lebesgue-almost everywhere
for locally Lebesgue-integrable `f`. -/
theorem LocallyIntegrable.ae_deriv_integral_from_zero {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, deriv (fun x ↦ ∫ t in (0 : ℝ)..x, f t) x = f x := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf] with x hx
  exact (hx 0).deriv

end MeasureTheory
