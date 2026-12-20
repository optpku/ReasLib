/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.InfiniteRelaxation.FourPiece
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# A perturbation of the four-piece group function

At `t = 3 / 10` and `f = 9 / 10`, the central additivity projections leave
a gap. A continuous period-one perturbation is supported in that gap.
Adding and subtracting it gives two distinct functions with the original
coefficient as their midpoint. Subadditivity checks on the affine cells
establish minimal validity of both components, proving that the original
coefficient at these parameters fails extremality.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.5.
-/

@[expose] public section

namespace FourPiecePeriodic

/-- The admissible specialization `t = 3/10`, `f = 9/10` has a genuine gap between the central
coordinate and sum projections. -/
theorem unshifted_centralCoverage_fails_at_rational_pair :
    let t : ℝ := 3 / 10
    let f : ℝ := 9 / 10
    0 < t ∧ 1 / 2 + t ≤ f ∧ f < 1 ∧
      (pi2MiddleLeftBreakpoint t f + pi2MiddleRightBreakpoint t f) / 4 <
        pi2MiddleLeftBreakpoint t f := by
  -- Exact rational normalization verifies both admissibility and the uncovered central gap.
  norm_num [pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint]

/-- The admissible parameters `t = 3 / 10`, `f = 9 / 10` do not satisfy the stronger inequality
equivalent to central projection coverage. -/
theorem unshifted_strongBound_fails_at_rational_pair :
    let t : ℝ := 3 / 10
    let f : ℝ := 9 / 10
    0 < t ∧ 1 / 2 + t ≤ f ∧ f < 1 ∧ ¬ (2 / 3 + t ≤ f) := by
  -- Normalize all four rational inequalities, separating the stated range from the missing bound.
  norm_num

/-- At the admissible specialization `t = 3/10`, `f = 9/10`, the central coordinate and sum
projections leave the explicit open gap `(33/70, 22/35)`. -/
theorem unshifted_projectionValues_at_rational_pair :
    let t : ℝ := 3 / 10
    let f : ℝ := 9 / 10
    let β : ℝ := pi2MiddleLeftBreakpoint t f
    let γ : ℝ := pi2MiddleRightBreakpoint t f
    β = 11 / 35 ∧ γ = 11 / 14 ∧ γ - β = 33 / 70 ∧
      2 * β = 22 / 35 ∧ γ - β < 2 * β := by
  -- Normalize the two breakpoints first; the projection endpoints and strict gap are then exact
  -- rational consequences.
  norm_num [pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint]

/-- The piecewise-affine perturbation on the fundamental interval, supported between `33 / 70` and
`22 / 35` with knots at `143 / 280`, `11 / 20`, and `33 / 56`. -/
noncomputable def _root_.pi2CounterexamplePerturbationOnUnitInterval : ℝ → ℝ :=
  fun u ↦
    if _ : u ≤ (33 : ℝ) / 70 then
      0
    else if _ : u ≤ (143 : ℝ) / 280 then
      (u - 33 / 70) / (143 / 280 - 33 / 70)
    else if _ : u ≤ (33 : ℝ) / 56 then
      (11 / 20 - u) / (11 / 20 - 143 / 280)
    else if _ : u ≤ (22 : ℝ) / 35 then
      (u - 22 / 35) / (22 / 35 - 33 / 56)
    else
      0

/-- Extend the raw perturbation with period one. -/
noncomputable def _root_.pi2CounterexamplePerturbation : ℝ → ℝ :=
  onePeriodicExtension pi2CounterexamplePerturbationOnUnitInterval

/-- The unshifted four-piece function at `t = 3 / 10` and `f = 9 / 10` plus `sigma / 12` times the
period-one perturbation. -/
noncomputable def _root_.pi2CounterexampleComponent (sigma : ℝ) : ℝ → ℝ :=
  fun r ↦
    example_6_23_pi2 (3 / 10) (9 / 10) r +
      (sigma / 12) * pi2CounterexamplePerturbation r

/-- The perturbation inherits period one from the canonical extension. -/
theorem perturbation_periodic :
    Function.Periodic pi2CounterexamplePerturbation 1 := by
  -- Periodicity is supplied directly by the owner of the extension construction.
  exact onePeriodicExtension_periodic _

/-- Evaluation of the periodic perturbation reduces to the fractional part. -/
theorem perturbation_eq_fract (r : ℝ) :
    pi2CounterexamplePerturbation r =
      pi2CounterexamplePerturbation (Int.fract r) := by
  -- Unfold both periodic extensions and use that a fractional part is already in `[0,1)`.
  rw [pi2CounterexamplePerturbation, onePeriodicExtension_apply,
    onePeriodicExtension_apply]
  exact congrArg pi2CounterexamplePerturbationOnUnitInterval
    (Int.fract_eq_self.2 ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩).symm

/-- Reflection about `11/20` negates the raw perturbation on the relevant part of the fundamental
interval. -/
private theorem rawPerturbation_reflection
    {u : ℝ} (hu0 : 1 / 10 ≤ u) (hu1 : u ≤ 1) :
    pi2CounterexamplePerturbationOnUnitInterval u +
      pi2CounterexamplePerturbationOnUnitInterval (11 / 10 - u) = 0 := by
  -- The paired affine pieces have opposite values; impossible branch combinations are removed
  -- by the ordered rational endpoints.
  dsimp [pi2CounterexamplePerturbationOnUnitInterval]
  split_ifs
  all_goals norm_num [div_eq_mul_inv] at *
  all_goals linarith

/-- Reflection through the symmetry center for `f = 9/10` negates the periodic perturbation. -/
theorem perturbation_reflection (r : ℝ) :
    pi2CounterexamplePerturbation r +
      pi2CounterexamplePerturbation (-9 / 10 - r) = 0 := by
  let u : ℝ := Int.fract r
  have hu0 : 0 ≤ u := by simpa [u] using Int.fract_nonneg r
  have hu1 : u < 1 := by simpa [u] using Int.fract_lt_one r
  have hfirst : pi2CounterexamplePerturbation r = pi2CounterexamplePerturbation u := by
    simpa [u] using perturbation_eq_fract r
  have hsecond :
      pi2CounterexamplePerturbation (-9 / 10 - r) =
        pi2CounterexamplePerturbation (-9 / 10 - u) := by
    have hperiod :=
      perturbation_periodic.int_mul
        (-(Int.floor r)) (-9 / 10 - u)
    have harg :
        (-9 / 10 - u) + (((-(Int.floor r) : ℤ) : ℝ) * 1) = -9 / 10 - r := by
      dsimp [u]
      norm_num
      linarith [Int.fract_add_floor r]
    calc
      pi2CounterexamplePerturbation (-9 / 10 - r) =
          pi2CounterexamplePerturbation
            ((-9 / 10 - u) + (((-(Int.floor r) : ℤ) : ℝ) * 1)) :=
        congrArg pi2CounterexamplePerturbation harg.symm
      _ = pi2CounterexamplePerturbation (-9 / 10 - u) := hperiod
  rw [hfirst, hsecond]
  by_cases hsmall : u ≤ 1 / 10
  · have hu_le_left : u ≤ (33 : ℝ) / 70 := by
      norm_num at hsmall ⊢
      linarith
    have hfirst_zero : pi2CounterexamplePerturbation u = 0 := by
      rw [pi2CounterexamplePerturbation,
        onePeriodicExtension_eq_on_Ico _ hu0 hu1]
      simp [pi2CounterexamplePerturbationOnUnitInterval, hu_le_left]
    have hv0 : 0 ≤ (1 : ℝ) / 10 - u := by linarith
    have hv1 : (1 : ℝ) / 10 - u < 1 := by linarith
    have hv_le_left : (1 : ℝ) / 10 - u ≤ 33 / 70 := by
      norm_num
      linarith
    have hreflect_zero : pi2CounterexamplePerturbation (1 / 10 - u) = 0 := by
      rw [pi2CounterexamplePerturbation,
        onePeriodicExtension_eq_on_Ico _ hv0 hv1]
      dsimp [pi2CounterexamplePerturbationOnUnitInterval]
      rw [ite_eq_left hv_le_left]
    have hperiod :=
      perturbation_periodic.int_mul (1 : ℤ) (-9 / 10 - u)
    have hsecond_zero : pi2CounterexamplePerturbation (-9 / 10 - u) = 0 := by
      calc
        pi2CounterexamplePerturbation (-9 / 10 - u) =
            pi2CounterexamplePerturbation
              ((-9 / 10 - u) + (((1 : ℤ) : ℝ) * 1)) := hperiod.symm
        _ = pi2CounterexamplePerturbation (1 / 10 - u) := by
          congr 1
          norm_num
          ring
        _ = 0 := hreflect_zero
    rw [hfirst_zero, hsecond_zero, zero_add]
  · have hu_lower : 1 / 10 ≤ u := (lt_of_not_ge hsmall).le
    let v : ℝ := 11 / 10 - u
    have hv0 : 0 ≤ v := by
      dsimp [v]
      linarith
    have hv1 : v < 1 := by
      dsimp [v]
      linarith
    have hfirst_raw :
        pi2CounterexamplePerturbation u =
          pi2CounterexamplePerturbationOnUnitInterval u :=
      onePeriodicExtension_eq_on_Ico _ hu0 hu1
    have hsecond_raw :
        pi2CounterexamplePerturbation v =
          pi2CounterexamplePerturbationOnUnitInterval v :=
      onePeriodicExtension_eq_on_Ico _ hv0 hv1
    have hperiod :=
      perturbation_periodic.int_mul (2 : ℤ) (-9 / 10 - u)
    have hsecond_shift :
        pi2CounterexamplePerturbation (-9 / 10 - u) =
          pi2CounterexamplePerturbation v := by
      calc
        pi2CounterexamplePerturbation (-9 / 10 - u) =
            pi2CounterexamplePerturbation
              ((-9 / 10 - u) + (((2 : ℤ) : ℝ) * 1)) := hperiod.symm
        _ = pi2CounterexamplePerturbation v := by
          congr 1
          dsimp [v]
          norm_num
          ring
    rw [hfirst_raw, hsecond_shift, hsecond_raw]
    simpa [v] using
      rawPerturbation_reflection hu_lower hu1.le

/-- The perturbation has the prescribed values at its five interpolation knots. -/
theorem perturbation_knotValues :
    pi2CounterexamplePerturbation (33 / 70) = 0 ∧
      pi2CounterexamplePerturbation (143 / 280) = 1 ∧
        pi2CounterexamplePerturbation (11 / 20) = 0 ∧
          pi2CounterexamplePerturbation (33 / 56) = -1 ∧
            pi2CounterexamplePerturbation (22 / 35) = 0 := by
  -- All knots lie in `[0,1)`, so unfold the periodic extension and normalize its active branch.
  norm_num [pi2CounterexamplePerturbation, pi2CounterexamplePerturbationOnUnitInterval,
    onePeriodicExtension, Int.fract]

/-- The raw perturbation is continuous because its consecutive affine formulas agree at every
knot. -/
private theorem rawPerturbation_continuous :
    Continuous pi2CounterexamplePerturbationOnUnitInterval := by
  let a : ℝ := 33 / 70
  let b : ℝ := 143 / 280
  let c : ℝ := 11 / 20
  let d : ℝ := 33 / 56
  let e : ℝ := 22 / 35
  let g₀ : ℝ → ℝ := fun _ ↦ 0
  let g₁ : ℝ → ℝ := fun u ↦ (u - a) / (b - a)
  let g₂ : ℝ → ℝ := fun u ↦ (c - u) / (c - b)
  let g₃ : ℝ → ℝ := fun u ↦ (u - e) / (e - d)
  have hg₀ : Continuous g₀ := by
    fun_prop
  have hg₁ : Continuous g₁ := by
    fun_prop
  have hg₂ : Continuous g₂ := by
    fun_prop
  have hg₃ : Continuous g₃ := by
    fun_prop
  have hright : Continuous (fun u : ℝ ↦ if u ≤ e then g₃ u else g₀ u) := by
    -- The final affine segment returns to zero at `e`.
    refine Continuous.if_le hg₃ hg₀ continuous_id continuous_const ?_
    intro u hu
    have hue : u = e := by simpa [e] using hu
    subst u
    norm_num [g₃, g₀, d, e]
  have hmiddleRight :
      Continuous (fun u : ℝ ↦ if u ≤ d then g₂ u else if u ≤ e then g₃ u else g₀ u) := by
    -- The descending middle segment and final rising segment both take value `-1` at `d`.
    refine Continuous.if_le hg₂ hright continuous_id continuous_const ?_
    intro u hu
    have hud : u = d := by simpa [d] using hu
    subst u
    have hde : d ≤ e := by norm_num [d, e]
    norm_num [g₂, g₃, b, c, d, e, hde]
  have hmiddleLeft :
      Continuous
        (fun u : ℝ ↦
          if u ≤ b then g₁ u else if u ≤ d then g₂ u else if u ≤ e then g₃ u else g₀ u) := by
    -- The rising segment and the long descending segment both take value `1` at `b`.
    refine Continuous.if_le hg₁ hmiddleRight continuous_id continuous_const ?_
    intro u hu
    have hub : u = b := by simpa [b] using hu
    subst u
    have hbd : b ≤ d := by norm_num [b, d]
    norm_num [g₁, g₂, a, b, c, d, hbd]
  have hall :
      Continuous
        (fun u : ℝ ↦
          if u ≤ a then g₀ u
          else if u ≤ b then g₁ u
          else if u ≤ d then g₂ u
          else if u ≤ e then g₃ u
          else g₀ u) := by
    -- The first rising segment starts from the zero branch at `a`.
    refine Continuous.if_le hg₀ hmiddleLeft continuous_id continuous_const ?_
    intro u hu
    have hua : u = a := by simpa [a] using hu
    subst u
    have hab : a ≤ b := by norm_num [a, b]
    norm_num [g₀, g₁, a, b, hab]
  unfold pi2CounterexamplePerturbationOnUnitInterval
  simpa only [dite_eq_ite, a, b, c, d, e, g₀, g₁, g₂, g₃] using hall

/-- The periodic perturbation is continuous across the endpoints of its fundamental interval. -/
theorem perturbation_continuous :
    Continuous pi2CounterexamplePerturbation := by
  have hraw :
      ContinuousOn pi2CounterexamplePerturbationOnUnitInterval (Set.Icc (0 : ℝ) 1) :=
    rawPerturbation_continuous.continuousOn
  have hendpoints :
      pi2CounterexamplePerturbationOnUnitInterval 0 =
        pi2CounterexamplePerturbationOnUnitInterval 1 := by
    -- Both endpoints use a zero branch of the raw formula.
    norm_num [pi2CounterexamplePerturbationOnUnitInterval]
  exact hraw.comp_fract'' hendpoints

/-- The effective perturbation has absolute value at most one. -/
theorem perturbation_abs_le_one (r : ℝ) :
    |pi2CounterexamplePerturbation r| ≤ 1 := by
  have hfract_nonneg : 0 ≤ Int.fract r := Int.fract_nonneg r
  have hfract_lt_one : Int.fract r < 1 := Int.fract_lt_one r
  -- On every affine piece, endpoint monotonicity bounds the value between `-1` and `1`.
  rw [pi2CounterexamplePerturbation, onePeriodicExtension_apply]
  dsimp [pi2CounterexamplePerturbationOnUnitInterval]
  split_ifs with hleft hpeak htrough hright
  all_goals rw [abs_le]
  all_goals constructor <;> norm_num [div_eq_mul_inv] <;> linarith

/-- A nonzero perturbation value can occur only over the explicit central support interval. -/
theorem perturbation_fract_mem_of_ne_zero {r : ℝ}
    (hne : pi2CounterexamplePerturbation r ≠ 0) :
    Int.fract r ∈ Set.Icc ((33 : ℝ) / 70) (22 / 35) := by
  constructor
  · -- Below the left support endpoint the first zero branch is active.
    by_contra hleft
    have hfract_le : Int.fract r ≤ (33 : ℝ) / 70 :=
      le_of_lt (lt_of_not_ge hleft)
    apply hne
    simp [pi2CounterexamplePerturbation, pi2CounterexamplePerturbationOnUnitInterval,
      hfract_le]
  · -- Above the right support endpoint every nonzero affine branch has already ended.
    by_contra hright
    have hright_lt : (22 : ℝ) / 35 < Int.fract r := lt_of_not_ge hright
    have hnot_left : ¬ Int.fract r ≤ (33 : ℝ) / 70 := by
      apply not_le.mpr
      have : (33 : ℝ) / 70 < 22 / 35 := by norm_num
      exact lt_trans this hright_lt
    have hnot_peak : ¬ Int.fract r ≤ (143 : ℝ) / 280 := by
      apply not_le.mpr
      have : (143 : ℝ) / 280 < 22 / 35 := by norm_num
      exact lt_trans this hright_lt
    have hnot_trough : ¬ Int.fract r ≤ (33 : ℝ) / 56 := by
      apply not_le.mpr
      have : (33 : ℝ) / 56 < 22 / 35 := by norm_num
      exact lt_trans this hright_lt
    have hnot_right : ¬ Int.fract r ≤ (22 : ℝ) / 35 := not_le.mpr hright_lt
    apply hne
    simp [pi2CounterexamplePerturbation, pi2CounterexamplePerturbationOnUnitInterval,
      hnot_left, hnot_peak, hnot_trough, hnot_right]

/-- Every signed component is one-periodic. -/
theorem _root_.pi2CounterexampleComponent_periodic (sigma : ℝ) :
    Function.Periodic (pi2CounterexampleComponent sigma) 1 := by
  -- Periodicity is preserved by the pointwise linear combination defining the component.
  intro r
  dsimp [pi2CounterexampleComponent]
  rw [example_6_23_pi2_periodic, perturbation_periodic]

/-- Every signed component is continuous. -/
theorem _root_.pi2CounterexampleComponent_continuous (sigma : ℝ) :
    Continuous (pi2CounterexampleComponent sigma) := by
  -- Continuity is preserved by the pointwise affine combination defining the component.
  unfold pi2CounterexampleComponent
  exact (unshifted_continuous (t := 3 / 10) (f := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num)).add
      (continuous_const.mul perturbation_continuous)

/-- Every signed component vanishes at the origin. -/
theorem _root_.pi2CounterexampleComponent_zero (sigma : ℝ) :
    pi2CounterexampleComponent sigma 0 = 0 := by
  -- Both the source function and the supported perturbation vanish at `0`.
  dsimp [pi2CounterexampleComponent]
  rw [(unshifted_keyValues (by norm_num) (by norm_num) (by norm_num)).1]
  norm_num [pi2CounterexamplePerturbation, pi2CounterexamplePerturbationOnUnitInterval,
    onePeriodicExtension, Int.fract]

/-- Every signed component obeys the minimal-valid-function symmetry equation at `f = 9/10`. -/
theorem _root_.pi2CounterexampleComponent_symmetry (sigma r : ℝ) :
    pi2CounterexampleComponent sigma r +
      pi2CounterexampleComponent sigma (-9 / 10 - r) = 1 := by
  have hsource :=
    unshifted_symmetry (t := 3 / 10) (f := 9 / 10)
      (by norm_num) (by norm_num) (by norm_num) r
  have hperturb := perturbation_reflection r
  -- Normalize the two equivalent spellings of the rational reflection center before rewriting.
  have hsource' :
      example_6_23_pi2 (3 / 10) (9 / 10) r +
          example_6_23_pi2 (3 / 10) (9 / 10) (-9 / 10 - r) = 1 := by
    convert hsource using 1 <;> ring
  have hperturb' :
      pi2CounterexamplePerturbation r +
          pi2CounterexamplePerturbation (-9 / 10 - r) = 0 := by
    convert hperturb using 1 <;> ring
  -- Regroup source and perturbation terms, then use their complementary symmetry identities.
  dsimp [pi2CounterexampleComponent]
  calc
    example_6_23_pi2 (3 / 10) (9 / 10) r +
          (sigma / 12) * pi2CounterexamplePerturbation r +
        (example_6_23_pi2 (3 / 10) (9 / 10) (-9 / 10 - r) +
          (sigma / 12) * pi2CounterexamplePerturbation (-9 / 10 - r)) =
        (example_6_23_pi2 (3 / 10) (9 / 10) r +
          example_6_23_pi2 (3 / 10) (9 / 10) (-9 / 10 - r)) +
          (sigma / 12) *
            (pi2CounterexamplePerturbation r +
              pi2CounterexamplePerturbation (-9 / 10 - r)) := by ring
    _ = 1 := by rw [hsource', hperturb']; ring

/-- Both signed midpoint components are nonnegative. -/
theorem _root_.pi2CounterexampleComponent_nonneg {sigma : ℝ}
    (hsigma : sigma = 1 ∨ sigma = -1) (r : ℝ) :
    0 ≤ pi2CounterexampleComponent sigma r := by
  by_cases hzero : pi2CounterexamplePerturbation r = 0
  · -- Off the support, the component is exactly the already-proved nonnegative source.
    dsimp [pi2CounterexampleComponent]
    rw [hzero]
    norm_num
    exact unshifted_nonneg (by norm_num) (by norm_num) (by norm_num) r
  have hsupport := perturbation_fract_mem_of_ne_zero hzero
  have hcentral :
      Int.fract r ∈
        Set.Icc
          (pi2MiddleLeftBreakpoint (3 / 10) (9 / 10))
          (pi2MiddleRightBreakpoint (3 / 10) (9 / 10)) := by
    constructor
    · norm_num [pi2MiddleLeftBreakpoint] at *
      linarith
    · norm_num [pi2MiddleRightBreakpoint] at *
      linarith
  have hsource :
      example_6_23_pi2 (3 / 10) (9 / 10) r =
        Int.fract r / (2 - 9 / 10) := by
    calc
      example_6_23_pi2 (3 / 10) (9 / 10) r =
          example_6_23_pi2 (3 / 10) (9 / 10) (Int.fract r) :=
        unshifted_eq_fract _ _ _
      _ = Int.fract r / (2 - 9 / 10) :=
        example_6_23_pi2_eq_on_closedCentralCell
          (by norm_num) (by norm_num) (by norm_num) hcentral
  rcases abs_le.mp (perturbation_abs_le_one r) with
    ⟨hperturb_lower, hperturb_upper⟩
  dsimp [pi2CounterexampleComponent]
  rw [hsource]
  rcases hsigma with rfl | rfl
  · norm_num [div_eq_mul_inv]
    linarith [hsupport.1, hperturb_lower]
  · norm_num [div_eq_mul_inv]
    linarith [hsupport.1, hperturb_upper]

/-- The two signed components have midpoint exactly the unshifted four-piece function at `t = 3 /
10` and `f = 9 / 10`. -/
theorem _root_.pi2CounterexampleComponents_midpoint :
    example_6_23_pi2 (3 / 10) (9 / 10) =
      (1 / 2 : ℝ) • pi2CounterexampleComponent 1 +
        (1 / 2 : ℝ) • pi2CounterexampleComponent (-1) := by
  -- Pointwise expansion cancels the two opposite perturbation terms.
  ext r
  simp only [Pi.add_apply, Pi.smul_apply]
  dsimp [pi2CounterexampleComponent]
  ring

/-- The two signed midpoint components are distinct. -/
theorem _root_.pi2CounterexampleComponents_ne :
    pi2CounterexampleComponent 1 ≠ pi2CounterexampleComponent (-1) := by
  -- Equality at the positive peak would force the nonzero perturbation amplitude to vanish.
  intro hcomponents
  have hpeak := congrFun hcomponents (143 / 280)
  dsimp [pi2CounterexampleComponent] at hpeak
  rw [perturbation_knotValues.2.1] at hpeak
  norm_num at hpeak

/-- The five knots of the piecewise-affine perturbation are strictly ordered in the unit interval. -/
theorem perturbation_knotOrder :
    (0 : ℝ) < (33 : ℝ) / 70 ∧ (33 : ℝ) / 70 < (143 : ℝ) / 280 ∧
      (143 : ℝ) / 280 < (11 : ℝ) / 20 ∧ (11 : ℝ) / 20 < (33 : ℝ) / 56 ∧
        (33 : ℝ) / 56 < (22 : ℝ) / 35 ∧ (22 : ℝ) / 35 < 1 := by
  -- Exact normalization certifies that the interpolation data define consecutive segments.
  norm_num

/-- The perturbation knots are paired by reflection about the midpoint of the central cell at `f =
9/10`. -/
theorem perturbation_knotReflection :
    let f : ℝ := 9 / 10
    33 / 70 + 22 / 35 = 2 - f ∧
      143 / 280 + 33 / 56 = 2 - f ∧ 2 * (11 / 20) = 2 - f := by
  -- The paired endpoint sums and the doubled center all equal the reflection width `2 - f`.
  norm_num

/-- The lower endpoints of the eight affine cells of a signed counterexample component. -/
noncomputable abbrev componentCellLower : Fin 8 → ℝ :=
  ![(0 : ℝ), 1 / 10, 11 / 35, 33 / 70, 143 / 280, 33 / 56, 22 / 35, 11 / 14]

/-- The upper endpoints of the eight affine cells of a signed counterexample component. -/
noncomputable abbrev componentCellUpper : Fin 8 → ℝ :=
  ![(1 / 10 : ℝ), 11 / 35, 33 / 70, 143 / 280, 33 / 56, 22 / 35, 11 / 14, 1]

/-- The slopes of the eight affine cells after adding `sigma / 12` times the perturbation. -/
noncomputable abbrev componentCellSlope (sigma : ℝ) : Fin 8 → ℝ :=
  ![(10 : ℝ), -10 / 3, 10 / 11, 10 / 11 + sigma * 70 / 33,
    10 / 11 - sigma * 70 / 33, 10 / 11 + sigma * 70 / 33, 10 / 11, -10 / 3]

/-- The intercepts of the eight affine cells after adding `sigma / 12` times the perturbation. -/
noncomputable abbrev componentCellIntercept (sigma : ℝ) : Fin 8 → ℝ :=
  ![(0 : ℝ), 4 / 3, 0, -sigma, sigma * 7 / 6, -sigma * 4 / 3, 0, 10 / 3]

/-- The perturbation vanishes before its support begins. -/
theorem perturbation_eq_zero_beforeSupport
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (33 / 70)) :
    pi2CounterexamplePerturbation u = 0 := by
  -- Reduce to the raw branch on `[0,1)` and select its initial zero piece.
  rw [pi2CounterexamplePerturbation,
    onePeriodicExtension_eq_on_Ico _ hu.1 (lt_of_le_of_lt hu.2 (by norm_num))]
  simp [pi2CounterexamplePerturbationOnUnitInterval, hu.2]

/-- The perturbation uses its first rising affine formula on the first support cell. -/
theorem perturbation_eq_on_firstRisingCell
    {u : ℝ} (hu : u ∈ Set.Icc ((33 : ℝ) / 70) (143 / 280)) :
    pi2CounterexamplePerturbation u =
      (u - 33 / 70) / (143 / 280 - 33 / 70) := by
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hu1 : u < 1 := lt_of_le_of_lt hu.2 (by norm_num)
  -- At the left endpoint both adjacent formulas are zero; elsewhere the rising branch is active.
  rw [pi2CounterexamplePerturbation,
    onePeriodicExtension_eq_on_Ico _ hu0 hu1]
  by_cases hleft : u = 33 / 70
  · subst u
    norm_num [pi2CounterexamplePerturbationOnUnitInterval]
  · have hnot_left : ¬ u ≤ (33 : ℝ) / 70 := by
      exact not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm hleft))
    simp [pi2CounterexamplePerturbationOnUnitInterval, hnot_left, hu.2]

/-- The perturbation uses its descending affine formula across the middle support cell. -/
theorem perturbation_eq_on_descendingCell
    {u : ℝ} (hu : u ∈ Set.Icc ((143 : ℝ) / 280) (33 / 56)) :
    pi2CounterexamplePerturbation u =
      (11 / 20 - u) / (11 / 20 - 143 / 280) := by
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hu1 : u < 1 := lt_of_le_of_lt hu.2 (by norm_num)
  -- At the left endpoint the rising and descending formulas agree; afterwards use the latter.
  rw [pi2CounterexamplePerturbation,
    onePeriodicExtension_eq_on_Ico _ hu0 hu1]
  by_cases hleft : u = 143 / 280
  · subst u
    norm_num [pi2CounterexamplePerturbationOnUnitInterval]
  · have hnot_first : ¬ u ≤ (33 : ℝ) / 70 := by
      exact not_le.mpr (lt_of_lt_of_le (by norm_num) hu.1)
    have hnot_peak : ¬ u ≤ (143 : ℝ) / 280 := by
      exact not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm hleft))
    simp [pi2CounterexamplePerturbationOnUnitInterval, hnot_first, hnot_peak, hu.2]

/-- The perturbation uses its last rising affine formula on the final support cell. -/
theorem perturbation_eq_on_lastRisingCell
    {u : ℝ} (hu : u ∈ Set.Icc ((33 : ℝ) / 56) (22 / 35)) :
    pi2CounterexamplePerturbation u =
      (u - 22 / 35) / (22 / 35 - 33 / 56) := by
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hu1 : u < 1 := lt_of_le_of_lt hu.2 (by norm_num)
  -- At the left endpoint both nonzero affine formulas give `-1`; afterwards use the last one.
  rw [pi2CounterexamplePerturbation,
    onePeriodicExtension_eq_on_Ico _ hu0 hu1]
  by_cases hleft : u = 33 / 56
  · subst u
    norm_num [pi2CounterexamplePerturbationOnUnitInterval]
  · have hnot_first : ¬ u ≤ (33 : ℝ) / 70 := by
      exact not_le.mpr (lt_of_lt_of_le (by norm_num) hu.1)
    have hnot_peak : ¬ u ≤ (143 : ℝ) / 280 := by
      exact not_le.mpr (lt_of_lt_of_le (by norm_num) hu.1)
    have hnot_trough : ¬ u ≤ (33 : ℝ) / 56 := by
      exact not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm hleft))
    simp [pi2CounterexamplePerturbationOnUnitInterval, hnot_first, hnot_peak,
      hnot_trough, hu.2]

/-- The perturbation vanishes after its support ends on the closed unit interval. -/
theorem perturbation_eq_zero_afterSupport
    {u : ℝ} (hu : u ∈ Set.Icc ((22 : ℝ) / 35) 1) :
    pi2CounterexamplePerturbation u = 0 := by
  by_cases hright : u = 1
  · subst u
    have hperiod := perturbation_periodic 0
    rw [zero_add] at hperiod
    rw [hperiod]
    exact perturbation_eq_zero_beforeSupport (by norm_num)
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hu1 : u < 1 := lt_of_le_of_ne hu.2 hright
  -- At the support endpoint the last affine formula is zero; beyond it the zero branch is active.
  rw [pi2CounterexamplePerturbation,
    onePeriodicExtension_eq_on_Ico _ hu0 hu1]
  by_cases hleft : u = 22 / 35
  · subst u
    norm_num [pi2CounterexamplePerturbationOnUnitInterval]
  · have hnot_first : ¬ u ≤ (33 : ℝ) / 70 := by
      exact not_le.mpr (lt_of_lt_of_le (by norm_num) hu.1)
    have hnot_peak : ¬ u ≤ (143 : ℝ) / 280 := by
      exact not_le.mpr (lt_of_lt_of_le (by norm_num) hu.1)
    have hnot_trough : ¬ u ≤ (33 : ℝ) / 56 := by
      exact not_le.mpr (lt_of_lt_of_le (by norm_num) hu.1)
    have hnot_right : ¬ u ≤ (22 : ℝ) / 35 := by
      exact not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm hleft))
    simp [pi2CounterexamplePerturbationOnUnitInterval, hnot_first, hnot_peak,
      hnot_trough, hnot_right]

/-- Every one of the eight counterexample cells has ordered endpoints. -/
theorem componentCellLower_le_upper :
    ∀ j : Fin 8, componentCellLower j ≤ componentCellUpper j := by
  -- Each cell endpoint comparison is an exact rational inequality.
  intro j
  fin_cases j <;> norm_num [componentCellLower, componentCellUpper]

/-- The eight consecutive counterexample cells cover `[0,1]`. -/
theorem componentCell_cover :
    Set.Icc (0 : ℝ) 1 ⊆
      ⋃ j : Fin 8,
        Set.Icc (componentCellLower j) (componentCellUpper j) := by
  intro x hx
  -- Select the first rational upper endpoint containing `x`.
  by_cases h₀ : x ≤ (1 : ℝ) / 10
  · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    norm_num [componentCellLower, componentCellUpper] at ⊢ h₀
    exact ⟨hx.1, h₀⟩
  by_cases h₁ : x ≤ (11 : ℝ) / 35
  · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    norm_num [componentCellLower, componentCellUpper] at ⊢ h₀ h₁
    exact ⟨h₀.le, h₁⟩
  by_cases h₂ : x ≤ (33 : ℝ) / 70
  · refine Set.mem_iUnion.mpr ⟨2, ?_⟩
    simpa [componentCellLower, componentCellUpper] using
      ⟨le_of_not_ge h₁, h₂⟩
  by_cases h₃ : x ≤ (143 : ℝ) / 280
  · refine Set.mem_iUnion.mpr ⟨3, ?_⟩
    simpa [componentCellLower, componentCellUpper] using
      ⟨le_of_not_ge h₂, h₃⟩
  by_cases h₄ : x ≤ (33 : ℝ) / 56
  · refine Set.mem_iUnion.mpr ⟨4, ?_⟩
    simpa [componentCellLower, componentCellUpper] using
      ⟨le_of_not_ge h₃, h₄⟩
  by_cases h₅ : x ≤ (22 : ℝ) / 35
  · refine Set.mem_iUnion.mpr ⟨5, ?_⟩
    simpa [componentCellLower, componentCellUpper] using
      ⟨le_of_not_ge h₄, h₅⟩
  by_cases h₆ : x ≤ (11 : ℝ) / 14
  · refine Set.mem_iUnion.mpr ⟨6, ?_⟩
    simpa [componentCellLower, componentCellUpper] using
      ⟨le_of_not_ge h₅, h₆⟩
  · refine Set.mem_iUnion.mpr ⟨7, ?_⟩
    simpa [componentCellLower, componentCellUpper] using
      ⟨le_of_not_ge h₆, hx.2⟩

/-- On each of its eight cells, a signed counterexample component agrees with the recorded affine
formula. -/
theorem component_eq_affineOnCell (sigma : ℝ) :
    ∀ (j : Fin 8) (x : ℝ),
      x ∈ Set.Icc (componentCellLower j) (componentCellUpper j) →
        pi2CounterexampleComponent sigma x =
          componentCellSlope sigma j * x +
            componentCellIntercept sigma j := by
  intro j x hx
  -- Each finite case combines one source affine formula with one perturbation affine formula.
  fin_cases j
  · norm_num [componentCellLower, componentCellUpper] at hx
    have hsource := example_6_23_pi2_eq_on_leftCell
      (t := (3 : ℝ) / 10) (f := (9 : ℝ) / 10) (u := x)
      (by norm_num) (by norm_num) (by norm_num)
      (show x ∈ Set.Icc (0 : ℝ)
          (pi2LeftBreakpoint (3 / 10) (9 / 10)) by
        norm_num [pi2LeftBreakpoint]
        exact hx)
    have hperturb := perturbation_eq_zero_beforeSupport
      (show x ∈ Set.Icc (0 : ℝ) (33 / 70) by
        exact ⟨hx.1, by linarith [hx.2]⟩)
    simp only [componentCellSlope, componentCellIntercept]
    dsimp [pi2CounterexampleComponent]
    rw [hsource, hperturb]
    norm_num [div_eq_mul_inv] <;> ring
  · norm_num [componentCellLower, componentCellUpper] at hx
    have hsource := example_6_23_pi2_eq_on_closedDescendingCell
      (t := (3 : ℝ) / 10) (f := (9 : ℝ) / 10) (u := x)
      (by norm_num) (by norm_num) (by norm_num)
      (show x ∈ Set.Icc
          (pi2LeftBreakpoint ((3 : ℝ) / 10) (9 / 10))
          (pi2MiddleLeftBreakpoint (3 / 10) (9 / 10)) by
        norm_num [pi2LeftBreakpoint, pi2MiddleLeftBreakpoint] at ⊢ hx
        exact hx)
    have hperturb := perturbation_eq_zero_beforeSupport
      (show x ∈ Set.Icc (0 : ℝ) (33 / 70) by constructor <;> linarith [hx.1, hx.2])
    simp only [componentCellSlope, componentCellIntercept]
    dsimp [pi2CounterexampleComponent]
    rw [hsource, hperturb]
    norm_num <;> ring
  · norm_num [componentCellLower, componentCellUpper] at hx
    have hsource := example_6_23_pi2_eq_on_closedCentralCell
      (t := (3 : ℝ) / 10) (f := (9 : ℝ) / 10) (u := x)
      (by norm_num) (by norm_num) (by norm_num)
      (show x ∈ Set.Icc
          (pi2MiddleLeftBreakpoint ((3 : ℝ) / 10) (9 / 10))
          (pi2MiddleRightBreakpoint (3 / 10) (9 / 10)) by
        norm_num [pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint] at ⊢ hx
        constructor <;> linarith [hx.1, hx.2])
    have hperturb := perturbation_eq_zero_beforeSupport
      (show x ∈ Set.Icc (0 : ℝ) (33 / 70) by
        exact ⟨by linarith [hx.1], hx.2⟩)
    simp only [componentCellSlope, componentCellIntercept]
    dsimp [pi2CounterexampleComponent]
    rw [hsource, hperturb]
    norm_num <;> ring
  · norm_num [componentCellLower, componentCellUpper] at hx
    have hsource := example_6_23_pi2_eq_on_closedCentralCell
      (t := (3 : ℝ) / 10) (f := (9 : ℝ) / 10) (u := x)
      (by norm_num) (by norm_num) (by norm_num)
      (show x ∈ Set.Icc
          (pi2MiddleLeftBreakpoint ((3 : ℝ) / 10) (9 / 10))
          (pi2MiddleRightBreakpoint (3 / 10) (9 / 10)) by
        norm_num [pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint] at ⊢ hx
        constructor <;> linarith [hx.1, hx.2])
    have hperturb := perturbation_eq_on_firstRisingCell hx
    simp only [componentCellSlope, componentCellIntercept]
    dsimp [pi2CounterexampleComponent]
    rw [hsource, hperturb]
    norm_num <;> ring
  · norm_num [componentCellLower, componentCellUpper] at hx
    have hsource := example_6_23_pi2_eq_on_closedCentralCell
      (t := (3 : ℝ) / 10) (f := (9 : ℝ) / 10) (u := x)
      (by norm_num) (by norm_num) (by norm_num)
      (show x ∈ Set.Icc
          (pi2MiddleLeftBreakpoint ((3 : ℝ) / 10) (9 / 10))
          (pi2MiddleRightBreakpoint (3 / 10) (9 / 10)) by
        norm_num [pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint] at ⊢ hx
        constructor <;> linarith [hx.1, hx.2])
    have hperturb := perturbation_eq_on_descendingCell hx
    simp only [componentCellSlope, componentCellIntercept]
    dsimp [pi2CounterexampleComponent]
    rw [hsource, hperturb]
    norm_num <;> ring
  · norm_num [componentCellLower, componentCellUpper] at hx
    have hsource := example_6_23_pi2_eq_on_closedCentralCell
      (t := (3 : ℝ) / 10) (f := (9 : ℝ) / 10) (u := x)
      (by norm_num) (by norm_num) (by norm_num)
      (show x ∈ Set.Icc
          (pi2MiddleLeftBreakpoint ((3 : ℝ) / 10) (9 / 10))
          (pi2MiddleRightBreakpoint (3 / 10) (9 / 10)) by
        norm_num [pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint] at ⊢ hx
        constructor <;> linarith [hx.1, hx.2])
    have hperturb := perturbation_eq_on_lastRisingCell hx
    simp only [componentCellSlope, componentCellIntercept]
    dsimp [pi2CounterexampleComponent]
    rw [hsource, hperturb]
    norm_num <;> ring
  · norm_num [componentCellLower, componentCellUpper] at hx
    have hsource := example_6_23_pi2_eq_on_closedCentralCell
      (t := (3 : ℝ) / 10) (f := (9 : ℝ) / 10) (u := x)
      (by norm_num) (by norm_num) (by norm_num)
      (show x ∈ Set.Icc
          (pi2MiddleLeftBreakpoint ((3 : ℝ) / 10) (9 / 10))
          (pi2MiddleRightBreakpoint (3 / 10) (9 / 10)) by
        norm_num [pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint] at ⊢ hx
        constructor <;> linarith [hx.1, hx.2])
    have hperturb := perturbation_eq_zero_afterSupport
      (show x ∈ Set.Icc ((22 : ℝ) / 35) 1 by
        exact ⟨hx.1, by linarith [hx.2]⟩)
    simp only [componentCellSlope, componentCellIntercept]
    dsimp [pi2CounterexampleComponent]
    rw [hsource, hperturb]
    norm_num <;> ring
  · norm_num [componentCellLower, componentCellUpper] at hx
    have hsource := example_6_23_pi2_eq_on_closedRightCell
      (t := (3 : ℝ) / 10) (f := (9 : ℝ) / 10) (u := x)
      (by norm_num) (by norm_num) (by norm_num)
      (show x ∈ Set.Icc
          (pi2MiddleRightBreakpoint ((3 : ℝ) / 10) (9 / 10)) 1 by
        norm_num [pi2MiddleRightBreakpoint] at ⊢ hx
        exact hx)
    have hperturb := perturbation_eq_zero_afterSupport
      (show x ∈ Set.Icc ((22 : ℝ) / 35) 1 by constructor <;> linarith [hx.1, hx.2])
    simp only [componentCellSlope, componentCellIntercept]
    dsimp [pi2CounterexampleComponent]
    rw [hsource, hperturb]
    norm_num <;> ring

/-- The signed component has an explicit eight-cell piecewise-linear witness on `[0,1]`. -/
noncomputable abbrev component_piecewiseOnUnitInterval (sigma : ℝ) :
    PiecewiseLinearOnInterval 0 1 (pi2CounterexampleComponent sigma) :=
  { pieces := 8
    lower := componentCellLower
    upper := componentCellUpper
    slope := componentCellSlope sigma
    intercept := componentCellIntercept sigma
    lower_le_upper := componentCellLower_le_upper
    cover := componentCell_cover
    eq_affine := component_eq_affineOnCell sigma }

/-- Every intrinsic breakpoint of a signed component is one of its nine rational cell endpoints. -/
theorem component_breakpoint_cases
    {sigma x : ℝ} (hx : PiecewiseLinearOnInterval.IsUnitBreakpoint (pi2CounterexampleComponent sigma) x) :
    x = 0 ∨ x = 1 / 10 ∨ x = 11 / 14 ∨ x = 11 / 35 ∨
      x = 22 / 35 ∨ x = 33 / 56 ∨ x = 33 / 70 ∨
        x = 143 / 280 ∨ x = 1 := by
  classical
  -- The witness-independent breakpoint belongs to the checkpoint set of the eight-cell model.
  have hxCheckpoint :=
    PiecewiseLinearOnInterval.IsUnitBreakpoint.mem_breakpointCheckpoints
      (hpiece := component_piecewiseOnUnitInterval sigma) hx
  have hxCases :
      x = 0 ∨ x = 1 ∨
        x ∈ (component_piecewiseOnUnitInterval sigma).breakpoints := by
    simpa [PiecewiseLinearOnInterval.breakpointCheckpoints] using hxCheckpoint
  rcases hxCases with hxZero | hxOne | hxRaw
  · exact Or.inl hxZero
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr hxOne)))))))
  · -- Expanding the endpoint vectors leaves exactly the displayed rational points.
    simp only [component_piecewiseOnUnitInterval,
      PiecewiseLinearOnInterval.breakpoints, Finset.mem_filter, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and] at hxRaw
    rcases hxRaw.1 with ⟨j, hj⟩ | ⟨j, hj⟩
    · fin_cases j <;>
        simp_all [componentCellLower, componentCellUpper]
    · fin_cases j <;>
        simp_all [componentCellLower, componentCellUpper]

/-- A strict slope drop between two consecutive recorded cells prevents local convexity at their
common endpoint. -/
theorem component_notLocallyConvexAt_of_slopeDrop
    {sigma : ℝ} {left right : Fin 8}
    (hmeet : componentCellUpper left = componentCellLower right)
    (hleft : componentCellLower left < componentCellUpper left)
    (hright : componentCellLower right < componentCellUpper right)
    (hdrop : componentCellSlope sigma right <
      componentCellSlope sigma left) :
    ¬ LocallyConvexAt (pi2CounterexampleComponent sigma)
      (componentCellUpper left) := by
  -- Feed the two adjacent affine cells to the general slope-drop obstruction.
  refine notLocallyConvexAt_of_affineSlopeDrop
    (a := componentCellLower left)
    (x := componentCellUpper left)
    (b := componentCellUpper right)
    (mLeft := componentCellSlope sigma left)
    (mRight := componentCellSlope sigma right)
    (cLeft := componentCellIntercept sigma left)
    (cRight := componentCellIntercept sigma right)
    hleft ?_ ?_ ?_ hdrop
  · simpa [hmeet] using hright
  · intro y hy
    exact component_eq_affineOnCell sigma left y hy
  · intro y hy
    have hyRight :
        y ∈ Set.Icc (componentCellLower right)
          (componentCellUpper right) := by
      simpa [hmeet] using hy
    exact component_eq_affineOnCell sigma right y hyRight

/-- For every perturbation coefficient, the component has a strict downward corner at `1 / 10`. -/
theorem component_notLocallyConvexAt_oneTenth (sigma : ℝ) :
    ¬ LocallyConvexAt (pi2CounterexampleComponent sigma) (1 / 10) := by
  have hmeet : componentCellUpper 0 = componentCellLower 1 := by
    simp [componentCellLower, componentCellUpper]
  have hleft : componentCellLower 0 < componentCellUpper 0 := by
    change (0 : ℝ) < 1 / 10
    norm_num
  have hright : componentCellLower 1 < componentCellUpper 1 := by
    change (1 / 10 : ℝ) < 11 / 35
    norm_num
  have hdrop : componentCellSlope sigma 1 <
      componentCellSlope sigma 0 := by
    change (-10 / 3 : ℝ) < 10
    norm_num
  have hnot := component_notLocallyConvexAt_of_slopeDrop
    hmeet hleft hright hdrop
  simpa [componentCellUpper, Matrix.cons_val_zero] using hnot

/-- For every perturbation coefficient, the component has a strict downward corner at `11 / 14`. -/
theorem component_notLocallyConvexAt_elevenFourteenths (sigma : ℝ) :
    ¬ LocallyConvexAt (pi2CounterexampleComponent sigma) (11 / 14) := by
  have hmeet : componentCellUpper 6 = componentCellLower 7 := by
    simp [componentCellLower, componentCellUpper]
  have hleft : componentCellLower 6 < componentCellUpper 6 := by
    change (22 / 35 : ℝ) < 11 / 14
    norm_num
  have hright : componentCellLower 7 < componentCellUpper 7 := by
    change (11 / 14 : ℝ) < 1
    norm_num
  have hdrop : componentCellSlope sigma 7 <
      componentCellSlope sigma 6 := by
    change (-10 / 3 : ℝ) < 10 / 11
    norm_num
  have hnot := component_notLocallyConvexAt_of_slopeDrop
    hmeet hleft hright hdrop
  simpa [componentCellUpper, Matrix.cons_val_zero] using hnot

/-- The positive signed component has a strict downward corner at `22 / 35`. -/
private theorem component_one_notLocallyConvexAt_22_35 :
    ¬ LocallyConvexAt (pi2CounterexampleComponent 1) (22 / 35) := by
  have hmeet : componentCellUpper 5 = componentCellLower 6 := by
    simp [componentCellLower, componentCellUpper]
  have hleft : componentCellLower 5 < componentCellUpper 5 := by
    change (33 / 56 : ℝ) < 22 / 35
    norm_num
  have hright : componentCellLower 6 < componentCellUpper 6 := by
    change (22 / 35 : ℝ) < 11 / 14
    norm_num
  have hdrop : componentCellSlope 1 6 < componentCellSlope 1 5 := by
    change (10 / 11 : ℝ) < 10 / 11 + 1 * 70 / 33
    norm_num
  have hnot := component_notLocallyConvexAt_of_slopeDrop
    hmeet hleft hright hdrop
  simpa [componentCellUpper, Matrix.cons_val_zero] using hnot

/-- The positive signed component has a strict downward corner at `143 / 280`. -/
private theorem component_one_notLocallyConvexAt_143_280 :
    ¬ LocallyConvexAt (pi2CounterexampleComponent 1) (143 / 280) := by
  have hmeet : componentCellUpper 3 = componentCellLower 4 := by
    simp [componentCellLower, componentCellUpper]
  have hleft : componentCellLower 3 < componentCellUpper 3 := by
    change (33 / 70 : ℝ) < 143 / 280
    norm_num
  have hright : componentCellLower 4 < componentCellUpper 4 := by
    change (143 / 280 : ℝ) < 33 / 56
    norm_num
  have hdrop : componentCellSlope 1 4 < componentCellSlope 1 3 := by
    change (10 / 11 - 1 * 70 / 33 : ℝ) < 10 / 11 + 1 * 70 / 33
    norm_num
  have hnot := component_notLocallyConvexAt_of_slopeDrop
    hmeet hleft hright hdrop
  simpa [componentCellUpper, Matrix.cons_val_zero] using hnot

/-- The negative signed component has a strict downward corner at `33 / 56`. -/
private theorem component_negOne_notLocallyConvexAt_33_56 :
    ¬ LocallyConvexAt (pi2CounterexampleComponent (-1)) (33 / 56) := by
  have hmeet : componentCellUpper 4 = componentCellLower 5 := by
    simp [componentCellLower, componentCellUpper]
  have hleft : componentCellLower 4 < componentCellUpper 4 := by
    change (143 / 280 : ℝ) < 33 / 56
    norm_num
  have hright : componentCellLower 5 < componentCellUpper 5 := by
    change (33 / 56 : ℝ) < 22 / 35
    norm_num
  have hdrop : componentCellSlope (-1) 5 <
      componentCellSlope (-1) 4 := by
    change (10 / 11 + (-1) * 70 / 33 : ℝ) < 10 / 11 - (-1) * 70 / 33
    norm_num
  have hnot := component_notLocallyConvexAt_of_slopeDrop
    hmeet hleft hright hdrop
  simpa [componentCellUpper, Matrix.cons_val_zero] using hnot

/-- The negative signed component has a strict downward corner at `33 / 70`. -/
private theorem component_negOne_notLocallyConvexAt_33_70 :
    ¬ LocallyConvexAt (pi2CounterexampleComponent (-1)) (33 / 70) := by
  have hmeet : componentCellUpper 2 = componentCellLower 3 := by
    simp [componentCellLower, componentCellUpper]
  have hleft : componentCellLower 2 < componentCellUpper 2 := by
    change (11 / 35 : ℝ) < 33 / 70
    norm_num
  have hright : componentCellLower 3 < componentCellUpper 3 := by
    change (33 / 70 : ℝ) < 143 / 280
    norm_num
  have hdrop : componentCellSlope (-1) 3 <
      componentCellSlope (-1) 2 := by
    change (10 / 11 + (-1) * 70 / 33 : ℝ) < 10 / 11
    norm_num
  have hnot := component_notLocallyConvexAt_of_slopeDrop
    hmeet hleft hright hdrop
  simpa [componentCellUpper, Matrix.cons_val_zero] using hnot

/-- Local convexity restricts the positive signed component to five rational checkpoints. -/
private theorem component_one_locallyConvexBreakpoint_cases
    {x : ℝ} (hx : PiecewiseLinearOnInterval.IsUnitBreakpoint (pi2CounterexampleComponent 1) x)
    (hconv : LocallyConvexAt (pi2CounterexampleComponent 1) x) :
    x = 0 ∨ x = 1 ∨ x = 11 / 35 ∨ x = 33 / 70 ∨ x = 33 / 56 := by
  -- Enumerate the nine endpoints and reject the four strict downward corners.
  rcases component_breakpoint_cases hx with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact (component_notLocallyConvexAt_oneTenth 1 hconv).elim
  · exact
      (component_notLocallyConvexAt_elevenFourteenths 1 hconv).elim
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact
      (component_one_notLocallyConvexAt_22_35 hconv).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact
      (component_one_notLocallyConvexAt_143_280
        hconv).elim
  · exact Or.inr (Or.inl rfl)

/-- Local convexity restricts the negative signed component to five rational checkpoints. -/
private theorem component_negOne_locallyConvexBreakpoint_cases
    {x : ℝ} (hx : PiecewiseLinearOnInterval.IsUnitBreakpoint (pi2CounterexampleComponent (-1)) x)
    (hconv : LocallyConvexAt (pi2CounterexampleComponent (-1)) x) :
    x = 0 ∨ x = 1 ∨ x = 11 / 35 ∨ x = 143 / 280 ∨ x = 22 / 35 := by
  -- The opposite sign reverses the three perturbation corners that remain locally convex.
  rcases component_breakpoint_cases hx with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact (component_notLocallyConvexAt_oneTenth (-1) hconv).elim
  · exact
      (component_notLocallyConvexAt_elevenFourteenths (-1) hconv).elim
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact
      (component_negOne_notLocallyConvexAt_33_56
        hconv).elim
  · exact
      (component_negOne_notLocallyConvexAt_33_70
        hconv).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inl rfl)

/-- The positive signed component is subadditive at every pair of locally convex intrinsic
unit-interval breakpoints. -/
private theorem component_one_subadditiveAtBreakpoints
    {a b : ℝ} (ha : PiecewiseLinearOnInterval.IsUnitBreakpoint (pi2CounterexampleComponent 1) a)
    (hb : PiecewiseLinearOnInterval.IsUnitBreakpoint (pi2CounterexampleComponent 1) b)
    (hconvA : LocallyConvexAt (pi2CounterexampleComponent 1) a)
    (hconvB : LocallyConvexAt (pi2CounterexampleComponent 1) b) :
    pi2CounterexampleComponent 1 (a + b) ≤
      pi2CounterexampleComponent 1 a + pi2CounterexampleComponent 1 b := by
  -- Reduce to the five-by-five rational table supplied by the slope-drop analysis.
  rcases component_one_locallyConvexBreakpoint_cases ha hconvA with
    rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases component_one_locallyConvexBreakpoint_cases hb hconvB with
      rfl | rfl | rfl | rfl | rfl
  all_goals
    norm_num [pi2CounterexampleComponent, example_6_23_pi2_apply,
      pi2CounterexamplePerturbation, pi2CounterexamplePerturbationOnUnitInterval,
      onePeriodicExtension, Int.fract]

/-- The negative signed component is subadditive at every pair of locally convex intrinsic
unit-interval breakpoints. -/
private theorem component_negOne_subadditiveAtBreakpoints
    {a b : ℝ} (ha : PiecewiseLinearOnInterval.IsUnitBreakpoint (pi2CounterexampleComponent (-1)) a)
    (hb : PiecewiseLinearOnInterval.IsUnitBreakpoint (pi2CounterexampleComponent (-1)) b)
    (hconvA : LocallyConvexAt (pi2CounterexampleComponent (-1)) a)
    (hconvB : LocallyConvexAt (pi2CounterexampleComponent (-1)) b) :
    pi2CounterexampleComponent (-1) (a + b) ≤
      pi2CounterexampleComponent (-1) a + pi2CounterexampleComponent (-1) b := by
  -- The opposite sign has its own five-by-five rational checkpoint table.
  rcases component_negOne_locallyConvexBreakpoint_cases ha hconvA with
    rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases component_negOne_locallyConvexBreakpoint_cases hb hconvB with
      rfl | rfl | rfl | rfl | rfl
  all_goals
    norm_num [pi2CounterexampleComponent, example_6_23_pi2_apply,
      pi2CounterexamplePerturbation, pi2CounterexamplePerturbationOnUnitInterval,
      onePeriodicExtension, Int.fract]

/-- The positive signed component is globally subadditive. -/
theorem component_one_subadditive :
    Function.Subadditive (pi2CounterexampleComponent 1) := by
  -- The finite locally convex breakpoint checks imply global subadditivity.
  have hsymmetry :
      ∀ r : ℝ, pi2CounterexampleComponent 1 r +
        pi2CounterexampleComponent 1 (-(9 / 10) - r) = 1 := by
    intro r
    simpa only [neg_div] using pi2CounterexampleComponent_symmetry 1 r
  refine ReasLib.Optimization.IntegerProgramming.GomoryGroup.subadditive_of_locallyConvex_breakpoint_checks
    (f := (9 : ℝ) / 10) (pi2CounterexampleComponent_periodic 1)
    (pi2CounterexampleComponent_continuous 1)
    (pi2CounterexampleComponent_nonneg (Or.inl rfl))
    (pi2CounterexampleComponent_zero 1)
    (component_piecewiseOnUnitInterval 1) hsymmetry ?_
  intro a b ha hb hconvA hconvB
  exact component_one_subadditiveAtBreakpoints
    ha hb hconvA hconvB

/-- The negative signed component is globally subadditive. -/
theorem component_negOne_subadditive :
    Function.Subadditive (pi2CounterexampleComponent (-1)) := by
  -- Apply the same global criterion to the mirrored finite checkpoint calculation.
  have hsymmetry :
      ∀ r : ℝ, pi2CounterexampleComponent (-1) r +
        pi2CounterexampleComponent (-1) (-(9 / 10) - r) = 1 := by
    intro r
    simpa only [neg_div] using pi2CounterexampleComponent_symmetry (-1) r
  refine ReasLib.Optimization.IntegerProgramming.GomoryGroup.subadditive_of_locallyConvex_breakpoint_checks
    (f := (9 : ℝ) / 10) (pi2CounterexampleComponent_periodic (-1))
    (pi2CounterexampleComponent_continuous (-1))
    (pi2CounterexampleComponent_nonneg (Or.inr rfl))
    (pi2CounterexampleComponent_zero (-1))
    (component_piecewiseOnUnitInterval (-1)) hsymmetry ?_
  intro a b ha hb hconvA hconvB
  exact component_negOne_subadditiveAtBreakpoints
    ha hb hconvA hconvB

/-- The positive signed component is a minimal valid function for scalar shift `9 / 10`. -/
theorem component_one_isMinimal :
    pure_integer_minimal_valid_function_on_R (9 / 10) (pi2CounterexampleComponent 1) := by
  -- Package nonnegativity, subadditivity, periodicity, and symmetry via the minimality criterion.
  change pure_integer_minimal_valid_function (fun _ : Fin 1 ↦ (9 : ℝ) / 10)
    (fun r : Fin 1 → ℝ ↦ pi2CounterexampleComponent 1 (r 0))
  refine pure_integer_minimal_valid_function.of_subadditive_periodic_symmetry
    ?_ ?_ ?_ ?_ ?_
  · intro r
    exact pi2CounterexampleComponent_nonneg (Or.inl rfl) (r 0)
  · exact pi2CounterexampleComponent_zero 1
  · intro r s
    exact component_one_subadditive (r 0) (s 0)
  · intro r w
    have hperiod := (pi2CounterexampleComponent_periodic 1).int_mul (w 0) (r 0)
    simpa [one_mul, add_comm, add_left_comm, add_assoc] using hperiod.symm
  · intro r
    have hsym := pi2CounterexampleComponent_symmetry 1 (r 0)
    simpa only [Pi.neg_apply, Pi.sub_apply, neg_div] using hsym

/-- The negative signed component is a minimal valid function for scalar shift `9 / 10`. -/
theorem component_negOne_isMinimal :
    pure_integer_minimal_valid_function_on_R (9 / 10) (pi2CounterexampleComponent (-1)) := by
  -- Package the mirrored component through the same canonical minimality criterion.
  change pure_integer_minimal_valid_function (fun _ : Fin 1 ↦ (9 : ℝ) / 10)
    (fun r : Fin 1 → ℝ ↦ pi2CounterexampleComponent (-1) (r 0))
  refine pure_integer_minimal_valid_function.of_subadditive_periodic_symmetry
    ?_ ?_ ?_ ?_ ?_
  · intro r
    exact pi2CounterexampleComponent_nonneg (Or.inr rfl) (r 0)
  · exact pi2CounterexampleComponent_zero (-1)
  · intro r s
    exact component_negOne_subadditive (r 0) (s 0)
  · intro r w
    have hperiod := (pi2CounterexampleComponent_periodic (-1)).int_mul (w 0) (r 0)
    simpa [one_mul, add_comm, add_left_comm, add_assoc] using hperiod.symm
  · intro r
    have hsym := pi2CounterexampleComponent_symmetry (-1) (r 0)
    simpa only [Pi.neg_apply, Pi.sub_apply, neg_div] using hsym

/-- The positive signed minimal component is valid for scalar shift `9 / 10`. -/
theorem component_one_isValid :
    pure_integer_valid_function_on_R (9 / 10) (pi2CounterexampleComponent 1) := by
  -- Project the two validity fields from the proved minimal-valid-function certificate.
  exact
    { nonneg := component_one_isMinimal.nonneg
      one_le_sum := component_one_isMinimal.one_le_sum }

/-- The negative signed minimal component is valid for scalar shift `9 / 10`. -/
theorem component_negOne_isValid :
    pure_integer_valid_function_on_R (9 / 10) (pi2CounterexampleComponent (-1)) := by
  -- Project the validity fields from the minimal-valid-function certificate.
  exact
    { nonneg := component_negOne_isMinimal.nonneg
      one_le_sum := component_negOne_isMinimal.one_le_sum }

/-- The admissible specialization `t = 3/10`, `f = 9/10` is not extreme. -/
theorem unshifted_not_isExtreme_at_rational_pair :
    ¬ pure_integer_extreme_valid_function_on_R (9 / 10)
      (example_6_23_pi2 (3 / 10) (9 / 10)) := by
  intro hExtreme
  have hMidpointVector :
      (fun r : Fin 1 → ℝ ↦ example_6_23_pi2 (3 / 10) (9 / 10) (r 0)) =
        (1 / 2 : ℝ) • (fun r : Fin 1 → ℝ ↦ pi2CounterexampleComponent 1 (r 0)) +
          (1 / 2 : ℝ) •
            (fun r : Fin 1 → ℝ ↦ pi2CounterexampleComponent (-1) (r 0)) := by
    -- Evaluate the already-proved scalar midpoint identity at the unique coordinate.
    ext r
    have hpoint := congrFun pi2CounterexampleComponents_midpoint (r 0)
    simpa only [Pi.add_apply, Pi.smul_apply] using hpoint
  have hComponentEqualities := hExtreme.eq_of_eq_midpoint
    component_one_isValid component_negOne_isValid
    hMidpointVector
  have hOne :
      example_6_23_pi2 (3 / 10) (9 / 10) = pi2CounterexampleComponent 1 := by
    ext r
    have hpoint := congrFun hComponentEqualities.1 (fun _ : Fin 1 ↦ r)
    simpa using hpoint
  have hNegOne :
      example_6_23_pi2 (3 / 10) (9 / 10) = pi2CounterexampleComponent (-1) := by
    ext r
    have hpoint := congrFun hComponentEqualities.2 (fun _ : Fin 1 ↦ r)
    simpa using hpoint
  -- Extremality would identify the two components, contradicting their peak values.
  exact pi2CounterexampleComponents_ne (hOne.symm.trans hNegOne)

end FourPiecePeriodic
