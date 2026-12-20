/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Continuity
public import ReasLib.Analysis.Convergence.RRate
public import ReasLib.Analysis.Convergence.QOrder
public import ReasLib.Analysis.Convergence.QRate
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar error majorants and R-convergence

A nonnegative scalar sequence that bounds each norm error forces
convergence if it tends to zero, and bounds the corresponding root rates.
At-least-linear and at-least-quadratic R-convergence are characterized by
majorants with the corresponding Q-rate. Exact linear and quadratic
R-convergence also require a positive root rate of the corresponding
order. R-superlinear convergence is characterized by a majorant with
first-order error ratios tending to zero.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 1.5.
-/

public section

open Filter

universe u

variable {E : Type u} [NormedAddCommGroup E]

/-- A scalar sequence `q` is a nonnegative majorant for the norm-error sequence of `x`
relative to `xStar` when each term of `q` is nonnegative and bounds `‖x k - xStar‖`. -/
@[expose] def IsNonnegErrorMajorant (x : ℕ → E) (xStar : E) (q : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 ≤ q k) ∧ ∀ k : ℕ, ‖x k - xStar‖ ≤ q k

/-- A nonnegative error majorant is characterized by pointwise nonnegativity and a
pointwise upper bound on the norm error. -/
theorem isNonnegErrorMajorant_iff (x : ℕ → E) (xStar : E) (q : ℕ → ℝ) :
    IsNonnegErrorMajorant x xStar q ↔
      (∀ k : ℕ, 0 ≤ q k) ∧ (∀ k : ℕ, ‖x k - xStar‖ ≤ q k) :=
  Iff.rfl

/-- A nonnegative scalar error majorant tending to `0` forces the underlying sequence
to converge to its proposed limit. -/
theorem IsNonnegErrorMajorant.tendsto
    {x : ℕ → E} {xStar : E} {q : ℕ → ℝ}
    (hq : IsNonnegErrorMajorant x xStar q)
    (hq0 : Tendsto q atTop (nhds 0)) :
    Tendsto x atTop (nhds xStar) := by
  rcases hq with ⟨_, hqBound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact
    squeeze_zero'
      (Eventually.of_forall fun k ↦ norm_nonneg _)
      (Eventually.of_forall hqBound)
      hq0

/-- At every admissible order `p`, a nonnegative error majorant tending to zero bounds
the sequence's `R`-rate by the majorant's own `R`-rate at zero. -/
theorem IsNonnegErrorMajorant.rRate_le
    {p : RRateOrder} {x : ℕ → E} {xStar : E} {q : ℕ → ℝ}
    (hq : IsNonnegErrorMajorant x xStar q)
    (hq0 : Tendsto q atTop (nhds 0)) :
    rRate p x xStar ≤ rRate p (fun k ↦ q k) 0 := by
  rcases hq with ⟨hqNonneg, hqBound⟩
  rw [rRate_eq_limsup, rRate_eq_limsup]
  have hu :
      Filter.IsCoboundedUnder
        (fun a b : ℝ ↦ a ≤ b)
        atTop
        (fun k ↦ Real.rpow (‖x k - xStar‖) (rRateExponent p k)) := by
    change
      ∃ b : ℝ,
        ∀ a : ℝ,
          (∀ᶠ k in atTop, Real.rpow (‖x k - xStar‖) (rRateExponent p k) ≤ a) → b ≤ a
    refine ⟨0, ?_⟩
    intro a ha
    rcases ha.exists with ⟨k, hk⟩
    exact le_trans (Real.rpow_nonneg (norm_nonneg _) _) hk
  have hv :
      Filter.IsBoundedUnder
        (fun a b : ℝ ↦ a ≤ b)
        atTop
        (fun k ↦ Real.rpow (‖(q k : ℝ) - 0‖) (rRateExponent p k)) := by
    change
      ∃ b : ℝ,
        ∀ᶠ k in atTop, Real.rpow (‖(q k : ℝ) - 0‖) (rRateExponent p k) ≤ b
    refine ⟨1, ?_⟩
    have hqLtOne : ∀ᶠ k in atTop, q k < 1 :=
      hq0.eventually (Iio_mem_nhds zero_lt_one)
    have hqNonnegEvent : ∀ᶠ k in atTop, 0 ≤ q k := Eventually.of_forall hqNonneg
    filter_upwards [hqLtOne, hqNonnegEvent] with k hk hqkNonneg
    have hNormLeOne : ‖(q k : ℝ) - 0‖ ≤ 1 := by
      simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hqkNonneg] using hk.le
    exact Real.rpow_le_one (norm_nonneg _) hNormLeOne (rRateExponent_nonneg p k)
  refine Filter.limsup_le_limsup (Eventually.of_forall ?_) hu hv
  intro k
  have hqNorm : ‖(q k : ℝ) - 0‖ = q k := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (hqNonneg k)]
  calc
    Real.rpow (‖x k - xStar‖) (rRateExponent p k)
        ≤ Real.rpow (q k) (rRateExponent p k) := by
          exact Real.rpow_le_rpow (norm_nonneg _) (hqBound k) (rRateExponent_nonneg p k)
    _ = Real.rpow (‖(q k : ℝ) - 0‖) (rRateExponent p k) := by
          rw [hqNorm]

/-- A nonnegative scalar sequence that converges `Q`-linearly to zero has
first `R`-rate strictly below one. -/
private theorem rRate_one_lt_one_of_nonneg_hasQLinearConvergenceTo
    {q : ℕ → ℝ} (hqNonneg : ∀ k : ℕ, 0 ≤ q k)
    (hq : HasQLinearConvergenceTo q 0) :
    rRate 1 q 0 < 1 := by
  rcases hq with ⟨β, hβ1, hβOrder⟩
  obtain ⟨γ, hβγ, hγ1⟩ := exists_between hβ1
  have hγ0 : 0 < γ := lt_trans hβOrder.beta_pos hβγ
  have hratioEvent :
      ∀ᶠ k in atTop, qErrorRatio q 0 1 k < γ :=
    hβOrder.ratio_tendsto.eventually (Iio_mem_nhds hβγ)
  have hnonzeroEvent : ∀ᶠ k in atTop, q k ≠ 0 := hβOrder.eventually_ne
  rcases (eventually_atTop.1 (hratioEvent.and hnonzeroEvent)) with ⟨N, hN⟩
  let A : ℝ := q N / γ ^ (N + 1)
  have hgeom : ∀ m : ℕ, q (N + m) ≤ A * γ ^ (N + m + 1) := by
    intro m
    induction m with
    | zero =>
        have hγpow_ne : γ ^ (N + 1) ≠ 0 := by positivity
        dsimp [A]
        have : q N = q N / γ ^ (N + 1) * γ ^ (N + 1) := by
          field_simp [hγpow_ne]
        simpa using this.le
    | succ m hm =>
        rcases hN (N + m) (Nat.le_add_right N m) with ⟨hkRatio, hkNe⟩
        have hkPos : 0 < q (N + m) := lt_of_le_of_ne (hqNonneg _) (Ne.symm hkNe)
        have hstep : q (N + m + 1) ≤ γ * q (N + m) := by
          have hkRatio' :
              q (N + m + 1) / q (N + m) < γ := by
            simpa [qErrorRatio_apply, abs_of_nonneg, hqNonneg (N + m), hqNonneg (N + m + 1)]
              using hkRatio
          exact (div_lt_iff₀ hkPos).1 hkRatio' |>.le
        calc
          q (N + (m + 1)) = q (N + m + 1) := by simp [Nat.add_assoc]
          _ ≤ γ * q (N + m) := hstep
          _ ≤ γ * (A * γ ^ (N + m + 1)) := by
                gcongr
          _ = A * γ ^ (N + m + 2) := by
                calc
                  γ * (A * γ ^ (N + m + 1))
                      = A * (γ * γ ^ (N + m + 1)) := by ring
                  _ = A * γ ^ (N + m + 2) := by rw [← pow_succ']
          _ = A * γ ^ (N + (m + 1) + 1) := by simp [Nat.add_assoc]
  obtain ⟨η, hγη, hη1⟩ := exists_between hγ1
  have hη0 : 0 < η := lt_trans hγ0 hγη
  have hbase : 1 < η / γ := by
    have hγpos : 0 < γ := hγ0
    field_simp [hγpos.ne']
    linarith
  have hpowTop :
      Tendsto (fun n : ℕ ↦ (η / γ) ^ (N + n + 1)) atTop atTop := by
    convert
      (tendsto_pow_atTop_atTop_of_one_lt hbase).comp (Filter.tendsto_add_atTop_nat (N + 1))
        using 1
    ext n
    simp [Nat.add_assoc, Nat.add_left_comm]
  have hAbsorb :
      ∀ᶠ n in atTop, A ≤ (η / γ) ^ (N + n + 1) := by
    exact (hpowTop.eventually_gt_atTop A).mono fun _ hn ↦ hn.le
  have hEtaBound :
      ∀ᶠ n in atTop, q n ≤ η ^ (n + 1) := by
    rcases (eventually_atTop.1 hAbsorb) with ⟨M, hM⟩
    refine eventually_atTop.2 ⟨N + M, ?_⟩
    intro n hn
    have hNn : N ≤ n := le_trans (Nat.le_add_right N M) hn
    have hMn : M ≤ n - N := by
      have hn' : M + N ≤ n := by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hn
      exact (Nat.le_sub_iff_add_le hNn).2 hn'
    have hA : A ≤ (η / γ) ^ (N + (n - N) + 1) := hM (n - N) hMn
    calc
      q n = q (N + (n - N)) := by rw [Nat.add_sub_of_le hNn]
      _ ≤ A * γ ^ (N + (n - N) + 1) := hgeom (n - N)
      _ ≤ ((η / γ) ^ (N + (n - N) + 1)) * γ ^ (N + (n - N) + 1) := by
            gcongr
      _ = η ^ (N + (n - N) + 1) := by
            have hγpow_ne : γ ^ (N + (n - N) + 1) ≠ 0 := by
              exact pow_ne_zero _ hγ0.ne'
            rw [div_pow, div_eq_mul_inv, mul_assoc]
            field_simp [hγpow_ne]
      _ = η ^ (n + 1) := by rw [Nat.add_sub_of_le hNn]
  have hRootLeEvent :
      ∀ᶠ n in atTop, Real.rpow (‖q n - 0‖) (rRateExponent 1 n) ≤ η := by
    filter_upwards [hEtaBound] with n hn
    have hrootLe :
        Real.rpow (q n) ((n + 1 : ℝ)⁻¹) ≤ η := by
      exact
        (Real.rpow_inv_le_iff_of_pos (hqNonneg n) hη0.le (by positivity)).2
          (by
            have hpowEq : η ^ ((n : ℝ) + 1) = η ^ (n + 1 : ℕ) := by
              rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by simp, Real.rpow_natCast]
            rw [hpowEq]
            exact hn)
    simpa [rRateExponent_eq, one_div, abs_of_nonneg (hqNonneg n)] using hrootLe
  have hRateLe : rRate 1 q 0 ≤ η := by
    rw [rRate_eq_limsup]
    have hCobounded :
        Filter.IsCoboundedUnder
          (fun a b : ℝ ↦ a ≤ b)
          atTop
          (fun n ↦ Real.rpow (‖q n - 0‖) (rRateExponent 1 n)) := by
      change
        ∃ b : ℝ,
          ∀ a : ℝ,
            (∀ᶠ n in atTop, Real.rpow (‖q n - 0‖) (rRateExponent 1 n) ≤ a) → b ≤ a
      refine ⟨0, ?_⟩
      intro a ha
      rcases ha.exists with ⟨n, hn⟩
      exact le_trans (Real.rpow_nonneg (norm_nonneg _) _) hn
    have hBounded :
        Filter.IsBoundedUnder
          (fun a b : ℝ ↦ a ≤ b)
          atTop
          (fun n ↦ Real.rpow (‖q n - 0‖) (rRateExponent 1 n)) := ⟨η, hRootLeEvent⟩
    refine (limsup_le_iff hCobounded hBounded).2 ?_
    · intro y hy
      filter_upwards [hRootLeEvent] with n hn
      exact lt_of_le_of_lt hn hy
  exact lt_of_le_of_lt hRateLe hη1

/-- Convergence to `xStar` with first `R`-rate below one is equivalent to
the existence of a nonnegative majorant of every norm error converging
`Q`-linearly to zero. -/
theorem rAtLeastLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant
    (x : ℕ → E) (xStar : E) :
    rAtLeastLinearConvergenceTo x xStar ↔
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQLinearConvergenceTo q 0 := by
  constructor
  · rintro ⟨hxTendsto, hRlt⟩
    obtain ⟨β, hβ0, hRβ, hβ1⟩ : ∃ β : ℝ, 0 < β ∧ rRate 1 x xStar < β ∧ β < 1 := by
      have hmax : max 0 (rRate 1 x xStar) < 1 := by
        exact max_lt_iff.mpr ⟨zero_lt_one, hRlt⟩
      obtain ⟨β, hβleft, hβ1⟩ := exists_between hmax
      refine ⟨β, lt_of_le_of_lt (le_max_left _ _) hβleft, ?_, hβ1⟩
      exact lt_of_le_of_lt (le_max_right _ _) hβleft
    have hrootLimsup :
        Filter.limsup
            (fun k ↦ Real.rpow (‖x k - xStar‖) (rRateExponent 1 k))
            atTop < β := by
      simpa [rRate_eq_limsup] using hRβ
    have hxNorm :
        Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop (nhds 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hxTendsto
      exact hxTendsto
    have hrootBound :
        Filter.IsBoundedUnder
          (fun a b : ℝ ↦ a ≤ b)
          atTop
          (fun k ↦ Real.rpow (‖x k - xStar‖) (rRateExponent 1 k)) := by
      change
        ∃ b : ℝ,
          ∀ᶠ k in atTop, Real.rpow (‖x k - xStar‖) (rRateExponent 1 k) ≤ b
      refine ⟨1, ?_⟩
      have hltOne : ∀ᶠ k in atTop, ‖x k - xStar‖ < 1 :=
        hxNorm.eventually (Iio_mem_nhds zero_lt_one)
      filter_upwards [hltOne] with k hk
      exact Real.rpow_le_one (norm_nonneg _) hk.le (rRateExponent_nonneg 1 k)
    have hrootEvent :
        ∀ᶠ k in atTop,
          Real.rpow (‖x k - xStar‖) (rRateExponent 1 k) < β :=
      eventually_lt_of_limsup_lt hrootLimsup hrootBound
    rcases (eventually_atTop.1 hrootEvent) with ⟨N, hN⟩
    let s : ℝ :=
      (Finset.range (N + 1)).sup' (by simp) (fun k ↦ ‖x k - xStar‖ / β ^ (k + 1))
    let C : ℝ := max 1 s
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 s)
    refine ⟨fun k : ℕ ↦ C * β ^ (k + 1), ?_⟩
    refine ⟨?_, HasQLinearConvergenceTo.scaledGeometric hC hβ0 hβ1⟩
    constructor
    · intro k
      positivity
    · intro k
      by_cases hk : k ≤ N
      · have hk_mem : k ∈ Finset.range (N + 1) := by
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
        have hs_le :
            ‖x k - xStar‖ / β ^ (k + 1) ≤ s := by
          simpa only [s] using
            (Finset.le_sup' (fun j ↦ ‖x j - xStar‖ / β ^ (j + 1)) hk_mem :
              ‖x k - xStar‖ / β ^ (k + 1) ≤
                (Finset.range (N + 1)).sup' (by simp) (fun j ↦ ‖x j - xStar‖ / β ^ (j + 1)))
        have hβpow_pos : 0 < β ^ (k + 1) := by
          exact pow_pos hβ0 _
        have hsC : s ≤ C := le_max_right 1 s
        calc
          ‖x k - xStar‖
              ≤ s * β ^ (k + 1) := by
                  exact (div_le_iff₀ hβpow_pos).mp hs_le
          _ ≤ C * β ^ (k + 1) := by
                  gcongr
      · have hk_ge : N ≤ k := Nat.le_of_lt (lt_of_not_ge hk)
        have hrootk :
            Real.rpow (‖x k - xStar‖) ((k + 1 : ℝ)⁻¹) < β := by
          simpa [rRateExponent_eq, one_div] using hN k hk_ge
        have hnorm_lt : ‖x k - xStar‖ < β ^ (k + 1 : ℝ) := by
          exact
            (Real.rpow_inv_lt_iff_of_pos (norm_nonneg _) hβ0.le (by positivity)).1 hrootk
        calc
          ‖x k - xStar‖ ≤ β ^ ((k + 1 : ℕ) : ℝ) := by
            simpa [Nat.cast_add] using le_of_lt hnorm_lt
          _ = β ^ (k + 1 : ℕ) := by rw [Real.rpow_natCast]
          _ = 1 * β ^ (k + 1) := by ring
          _ ≤ C * β ^ (k + 1) := by
            gcongr
            exact le_max_left 1 s
  · rintro ⟨q, hqMajorant, hqLinear⟩
    refine ⟨?_, ?_⟩
    · exact hqMajorant.tendsto hqLinear.tendsto
    · have hxRate : rRate 1 x xStar ≤ rRate 1 q 0 :=
        hqMajorant.rRate_le hqLinear.tendsto
      rcases hqMajorant with ⟨hqNonneg, _⟩
      have hqRate : rRate 1 q 0 < 1 :=
        rRate_one_lt_one_of_nonneg_hasQLinearConvergenceTo hqNonneg hqLinear
      exact lt_of_le_of_lt hxRate hqRate

/-- Exact `R`-linear convergence is equivalent to positivity of the first `R`-rate
and the existence of a nonnegative majorant of every norm error converging
`Q`-linearly to zero. -/
theorem rLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant
    (x : ℕ → E) (xStar : E) :
    rLinearConvergenceTo x xStar ↔
      (0 < rRate 1 x xStar ∧
        ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQLinearConvergenceTo q 0) := by
  constructor
  · intro hx
    have hAtLeast : rAtLeastLinearConvergenceTo x xStar := ⟨hx.1, hx.2.2⟩
    refine ⟨hx.2.1, ?_⟩
    exact (rAtLeastLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant x xStar).1 hAtLeast
  · rintro ⟨hRpos, hq⟩
    rcases (rAtLeastLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant x xStar).2 hq with
      ⟨hxTendsto, hxlt⟩
    exact ⟨hxTendsto, hRpos, hxlt⟩

/-- If the first `R`-rate is positive, conjoining that positivity with the
existence of a nonnegative `Q`-linear error majorant is equivalent to
the majorant existence condition alone. -/
@[simp] theorem rLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant_aux
    {x : ℕ → E} {xStar : E} (hRpos : 0 < rRate 1 x xStar) :
    (0 < rRate 1 x xStar ∧
        ∃ q : ℕ → ℝ,
          IsNonnegErrorMajorant x xStar q ∧
          HasQLinearConvergenceTo q 0) ↔
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQLinearConvergenceTo q 0 :=
  and_iff_right hRpos

/-- A nonnegative scalar sequence that converges `Q`-quadratically to zero has
second `R`-rate strictly below one. -/
private theorem rRate_two_lt_one_of_nonneg_hasQQuadraticConvergenceTo
    {q : ℕ → ℝ} (hqNonneg : ∀ k : ℕ, 0 ≤ q k)
    (hq : HasQQuadraticConvergenceTo q 0) :
    rRate 2 q 0 < 1 := by
  rcases hq with ⟨β, hβOrder⟩
  rcases hβOrder.hasEventualRpowErrorEstimateTo with ⟨C, hCpos, hEstimate⟩
  let B : ℝ := max 1 C
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  have hBgeOne : 1 ≤ B := le_max_left 1 C
  have hBgeC : C ≤ B := le_max_right 1 C
  have hScaledTendstoZero : Tendsto (fun k : ℕ ↦ B * q k) atTop (nhds 0) := by
    simpa [B] using (tendsto_const_nhds.mul hβOrder.tendsto)
  have hQuadraticEvent :
      ∀ᶠ k in atTop, q (k + 1) ≤ B * (q k) ^ 2 := by
    filter_upwards [hEstimate] with k hk
    have hk' : q (k + 1) ≤ C * (q k) ^ 2 := by
      simpa [abs_of_nonneg, hqNonneg k, hqNonneg (k + 1), Real.rpow_natCast] using hk
    calc
      q (k + 1) ≤ C * (q k) ^ 2 := hk'
      _ ≤ B * (q k) ^ 2 := by
        gcongr
  have hSmallEvent : ∀ᶠ k in atTop, B * q k < 1 := by
    exact hScaledTendstoZero.eventually (Iio_mem_nhds zero_lt_one)
  rcases (eventually_atTop.1 (hQuadraticEvent.and hSmallEvent)) with ⟨N, hN⟩
  let γ : ℝ := B * q N
  have hγNonneg : 0 ≤ γ := by
    exact mul_nonneg hBpos.le (hqNonneg N)
  have hγLtOne : γ < 1 := by
    simpa [γ] using (hN N le_rfl).2
  have hScaledBound : ∀ m : ℕ, B * q (N + m) ≤ γ ^ (2 ^ m : ℕ) := by
    intro m
    induction m with
    | zero =>
        -- The base case records the chosen small tail value.
        simp [γ]
    | succ m hm =>
        have hstep : q (N + m + 1) ≤ B * (q (N + m)) ^ 2 := by
          simpa [Nat.add_assoc] using (hN (N + m) (Nat.le_add_right N m)).1
        have hscaledStep : B * q (N + m + 1) ≤ (B * q (N + m)) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hstep hBpos.le
          simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using this
        calc
          B * q (N + (m + 1)) = B * q (N + m + 1) := by simp [Nat.add_assoc]
          _ ≤ (B * q (N + m)) ^ 2 := hscaledStep
          _ ≤ (γ ^ (2 ^ m : ℕ)) ^ 2 := by
                exact pow_le_pow_left₀ (mul_nonneg hBpos.le (hqNonneg (N + m))) hm 2
          _ = γ ^ (2 ^ (m + 1) : ℕ) := by
                rw [show 2 ^ (m + 1 : ℕ) = 2 ^ m * 2 by rw [pow_succ']; ring, pow_mul]
  have hGeomBound : ∀ m : ℕ, q (N + m) ≤ γ ^ (2 ^ m : ℕ) := by
    intro m
    have hscale := hScaledBound m
    have hle : q (N + m) ≤ B * q (N + m) := by
      nlinarith [hqNonneg (N + m), hBgeOne]
    exact le_trans hle hscale
  let δ : ℝ := Real.rpow γ (((2 : ℝ) ^ (N + 1 : ℕ))⁻¹)
  have hδLtOne : δ < 1 := by
    have hExpPos : 0 < (((2 : ℝ) ^ (N + 1 : ℕ))⁻¹) := by positivity
    exact Real.rpow_lt_one hγNonneg hγLtOne hExpPos
  have hRootLeEvent :
      ∀ᶠ n in atTop, Real.rpow (‖q n - 0‖) (rRateExponent 2 n) ≤ δ := by
    refine eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have hNn : N ≤ n := hn
    have hqGeom : q n ≤ γ ^ (2 ^ (n - N) : ℕ) := by
      rw [show n = N + (n - N) by exact (Nat.add_sub_of_le hNn).symm]
      simpa [Nat.add_sub_of_le hNn] using hGeomBound (n - N)
    have hRootLe :
        Real.rpow (q n) (rRateExponent 2 n) ≤
          Real.rpow (γ ^ (2 ^ (n - N) : ℕ)) (rRateExponent 2 n) := by
      exact Real.rpow_le_rpow (hqNonneg n) hqGeom (rRateExponent_nonneg 2 n)
    have hRootEq :
        Real.rpow (γ ^ (2 ^ (n - N) : ℕ)) (rRateExponent 2 n) = δ := by
      have hr2 : rRateExponent 2 n = (((2 : ℝ) ^ (n + 1 : ℕ))⁻¹) := by
        simp [rRateExponent_eq]
      rw [hr2]
      calc
        Real.rpow (γ ^ (2 ^ (n - N) : ℕ)) (((2 : ℝ) ^ (n + 1 : ℕ))⁻¹)
            = Real.rpow γ (((2 ^ (n - N) : ℕ) : ℝ) * (((2 : ℝ) ^ (n + 1 : ℕ))⁻¹)) := by
                rw [show γ ^ (2 ^ (n - N) : ℕ) = Real.rpow γ (((2 ^ (n - N) : ℕ) : ℝ)) by
                  simpa using (Real.rpow_natCast γ (2 ^ (n - N : ℕ))).symm]
                symm
                exact
                  Real.rpow_mul hγNonneg (((2 ^ (n - N) : ℕ) : ℝ))
                    (((2 : ℝ) ^ (n + 1 : ℕ))⁻¹)
        _ = Real.rpow γ (((2 : ℝ) ^ (N + 1 : ℕ))⁻¹) := by
              congr 2
              have hsum : N + 1 + (n - N) = n + 1 := by
                omega
              have hpowEq :
                  (2 : ℝ) ^ (n + 1 : ℕ) =
                    (2 : ℝ) ^ (N + 1 : ℕ) * (2 : ℝ) ^ (n - N : ℕ) := by
                rw [← pow_add, hsum]
              have hpowNNe : (2 : ℝ) ^ (N + 1 : ℕ) ≠ 0 := by positivity
              have hpowTailNe : (2 : ℝ) ^ (n - N : ℕ) ≠ 0 := by positivity
              calc
                (((2 ^ (n - N) : ℕ) : ℝ) : ℝ) * (((2 : ℝ) ^ (n + 1 : ℕ))⁻¹)
                    = (2 : ℝ) ^ (n - N : ℕ) * (((2 : ℝ) ^ (n + 1 : ℕ))⁻¹) := by simp
                _ = (2 : ℝ) ^ (n - N : ℕ) *
                      (((2 : ℝ) ^ (N + 1 : ℕ) * (2 : ℝ) ^ (n - N : ℕ))⁻¹) := by
                      rw [hpowEq]
                _ = (((2 : ℝ) ^ (N + 1 : ℕ))⁻¹) := by
                      field_simp [hpowNNe, hpowTailNe]
        _ = δ := by rfl
    simpa [rRateExponent_eq, abs_of_nonneg (hqNonneg n)] using hRootLe.trans_eq hRootEq
  have hRateLe : rRate 2 q 0 ≤ δ := by
    rw [rRate_eq_limsup]
    have hCobounded :
        Filter.IsCoboundedUnder
          (fun a b : ℝ ↦ a ≤ b)
          atTop
          (fun n ↦ Real.rpow (‖q n - 0‖) (rRateExponent 2 n)) := by
      change
        ∃ b : ℝ,
          ∀ a : ℝ,
            (∀ᶠ n in atTop, Real.rpow (‖q n - 0‖) (rRateExponent 2 n) ≤ a) → b ≤ a
      refine ⟨0, ?_⟩
      intro a ha
      rcases ha.exists with ⟨n, hn⟩
      exact le_trans (Real.rpow_nonneg (norm_nonneg _) _) hn
    have hBounded :
        Filter.IsBoundedUnder
          (fun a b : ℝ ↦ a ≤ b)
          atTop
          (fun n ↦ Real.rpow (‖q n - 0‖) (rRateExponent 2 n)) := ⟨δ, hRootLeEvent⟩
    exact (limsup_le_iff hCobounded hBounded).2 fun y hy ↦ by
      filter_upwards [hRootLeEvent] with n hn
      exact lt_of_le_of_lt hn hy
  exact lt_of_le_of_lt hRateLe hδLtOne

/-- For a sequence converging to `xStar` with zero first `R`-rate, the norm errors
raised to the powers `1 / (k + 1)` tend to zero. -/
private theorem rootErrorRpow_tendsto_zero_of_rRate_one_eq_zero
    {x : ℕ → E} {xStar : E}
    (hxTendsto : Tendsto x atTop (nhds xStar))
    (hR0 : rRate 1 x xStar = 0) :
    Tendsto (fun k : ℕ ↦ Real.rpow (‖x k - xStar‖) (rRateExponent 1 k)) atTop (nhds 0) := by
  have hxNorm :
      Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hxTendsto
    exact hxTendsto
  have hrootBound :
      Filter.IsBoundedUnder
        (fun a b : ℝ ↦ a ≤ b)
        atTop
        (fun k : ℕ ↦ Real.rpow (‖x k - xStar‖) (rRateExponent 1 k)) := by
    change
      ∃ b : ℝ,
        ∀ᶠ k in atTop, Real.rpow (‖x k - xStar‖) (rRateExponent 1 k) ≤ b
    refine ⟨1, ?_⟩
    have hltOne : ∀ᶠ k in atTop, ‖x k - xStar‖ < 1 :=
      hxNorm.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [hltOne] with k hk
    exact Real.rpow_le_one (norm_nonneg _) hk.le (rRateExponent_nonneg 1 k)
  -- Convert `rRate 1 = 0` into eventual smallness of the root-error sequence.
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  have hrootEvent :
      ∀ᶠ k in atTop, Real.rpow (‖x k - xStar‖) (rRateExponent 1 k) < ε := by
    have hlimsup : rRate 1 x xStar < ε := by simpa [hR0] using hε
    exact eventually_lt_of_limsup_lt (by simpa [rRate_eq_limsup] using hlimsup) hrootBound
  rcases (eventually_atTop.1 hrootEvent) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro k hk
  have hrootk : Real.rpow (‖x k - xStar‖) (rRateExponent 1 k) < ε := hN k hk
  have hnonneg : 0 ≤ Real.rpow (‖x k - xStar‖) (rRateExponent 1 k) :=
    Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hrootk

/-- A nonnegative scalar sequence converging to zero with an eventually nonzero
denominator and vanishing first-order `Q`-ratio has first `R`-rate zero. -/
private theorem rRate_one_eq_zero_of_nonneg_hasQRatioConvergenceTo_zero
    {q : ℕ → ℝ} (hqNonneg : ∀ k : ℕ, 0 ≤ q k)
    (hq : HasQRatioConvergenceTo q 0 1 0) :
    rRate 1 q 0 = 0 := by
  have hRateUpper : ∀ η : ℝ, 0 < η → rRate 1 q 0 ≤ η := by
    intro η hη
    obtain ⟨γ, hγpos, hγη, hγ1⟩ : ∃ γ : ℝ, 0 < γ ∧ γ < η ∧ γ < 1 := by
      refine ⟨min (η / 2) (1 / 2), ?_, ?_, ?_⟩
      · positivity
      · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let δ : ℝ := γ * ((2 : ℝ)⁻¹)
    have hδpos : 0 < δ := by
      dsimp [δ]
      positivity
    have hδltγ : δ < γ := by
      dsimp [δ]
      nlinarith
    have hratioEvent :
        ∀ᶠ k in atTop, qErrorRatio q 0 1 k < δ :=
      hq.ratio_tendsto.eventually (Iio_mem_nhds hδpos)
    have hnonzeroEvent : ∀ᶠ k in atTop, q k ≠ 0 := hq.eventually_ne
    rcases (eventually_atTop.1 (hratioEvent.and hnonzeroEvent)) with ⟨N, hN⟩
    have hgeom : ∀ m : ℕ, q (N + m) ≤ q N * δ ^ m := by
      intro m
      induction m with
      | zero =>
          simp
      | succ m hm =>
          rcases hN (N + m) (Nat.le_add_right N m) with ⟨hkRatio, hkNe⟩
          have hkPos : 0 < q (N + m) := lt_of_le_of_ne (hqNonneg _) (Ne.symm hkNe)
          have hstep : q (N + m + 1) ≤ δ * q (N + m) := by
            have hkRatio' :
                q (N + m + 1) / q (N + m) < δ := by
              simpa [qErrorRatio_apply, abs_of_nonneg, hqNonneg (N + m), hqNonneg (N + m + 1)]
                using hkRatio
            exact (div_lt_iff₀ hkPos).1 hkRatio' |>.le
          calc
            q (N + (m + 1)) = q (N + m + 1) := by simp [Nat.add_assoc]
            _ ≤ δ * q (N + m) := hstep
            _ ≤ δ * (q N * δ ^ m) := by
                  gcongr
            _ = q N * δ ^ (m + 1) := by
                  calc
                    δ * (q N * δ ^ m) = q N * (δ * δ ^ m) := by ring
                    _ = q N * δ ^ (m + 1) := by rw [← pow_succ']
    have hhalfTendsto : Tendsto (fun m : ℕ ↦ q N * ((2 : ℝ)⁻¹) ^ m) atTop (nhds 0) := by
      have hpow : Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa using hpow.const_mul (q N)
    have hgammaPowPos : 0 < γ ^ (N + 1) := by positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hhalfTendsto (γ ^ (N + 1)) hgammaPowPos
    have hRootLeEvent :
        ∀ᶠ n in atTop, Real.rpow (‖q n - 0‖) (rRateExponent 1 n) ≤ γ := by
      refine eventually_atTop.2 ⟨N + M, ?_⟩
      intro n hn
      have hNn : N ≤ n := le_trans (Nat.le_add_right N M) hn
      have hMn : M ≤ n - N := by
        have hsum : M + N ≤ n := by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hn
        exact (Nat.le_sub_iff_add_le hNn).2 hsum
      have hqHalf : q N * ((2 : ℝ)⁻¹) ^ (n - N) ≤ γ ^ (N + 1) := by
        have hdist : dist (q N * ((2 : ℝ)⁻¹) ^ (n - N)) 0 < γ ^ (N + 1) := hM (n - N) hMn
        have hnonneg :
            0 ≤ q N * ((2 : ℝ)⁻¹) ^ (n - N) := by
          exact mul_nonneg (hqNonneg N) (by positivity)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
        exact hdist.le
      have hqBound : q n ≤ γ ^ (n + 1 : ℕ) := by
        calc
          q n = q (N + (n - N)) := by rw [Nat.add_sub_of_le hNn]
          _ ≤ q N * δ ^ (n - N) := hgeom (n - N)
          _ = (q N * ((2 : ℝ)⁻¹) ^ (n - N)) * γ ^ (n - N) := by
                dsimp [δ]
                rw [mul_pow]
                ring
          _ ≤ γ ^ (N + 1) * γ ^ (n - N) := by gcongr
          _ = γ ^ (n + 1 : ℕ) := by
                have hsum : N + 1 + (n - N) = n + 1 := by omega
                rw [← pow_add, hsum]
      have hpowEq : γ ^ ((n : ℝ) + 1) = γ ^ (n + 1 : ℕ) := by
        rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by simp, Real.rpow_natCast]
      have hrootLe :
          Real.rpow (q n) ((n + 1 : ℝ)⁻¹) ≤ γ := by
        exact
          (Real.rpow_inv_le_iff_of_pos (hqNonneg n) hγpos.le (by positivity)).2
            (by simpa [hpowEq] using hqBound)
      simpa [rRateExponent_eq, one_div, abs_of_nonneg (hqNonneg n)] using hrootLe
    have hRateLe : rRate 1 q 0 ≤ γ := by
      rw [rRate_eq_limsup]
      have hCobounded :
          Filter.IsCoboundedUnder
            (fun a b : ℝ ↦ a ≤ b)
            atTop
            (fun n ↦ Real.rpow (‖q n - 0‖) (rRateExponent 1 n)) := by
        change
          ∃ b : ℝ,
            ∀ a : ℝ,
              (∀ᶠ n in atTop, Real.rpow (‖q n - 0‖) (rRateExponent 1 n) ≤ a) → b ≤ a
        refine ⟨0, ?_⟩
        intro a ha
        rcases ha.exists with ⟨n, hn⟩
        exact le_trans (Real.rpow_nonneg (norm_nonneg _) _) hn
      have hBounded :
          Filter.IsBoundedUnder
            (fun a b : ℝ ↦ a ≤ b)
            atTop
            (fun n ↦ Real.rpow (‖q n - 0‖) (rRateExponent 1 n)) := ⟨γ, hRootLeEvent⟩
      refine (limsup_le_iff hCobounded hBounded).2 ?_
      intro y hy
      filter_upwards [hRootLeEvent] with n hn
      exact lt_of_le_of_lt hn hy
    exact le_trans hRateLe hγη.le
  have hRateLeZero : rRate 1 q 0 ≤ 0 := by
    by_contra hpos
    have hRatePos : 0 < rRate 1 q 0 := lt_of_not_ge hpos
    have hRateSmall := hRateUpper (rRate 1 q 0 / 2) (by linarith)
    linarith
  exact le_antisymm hRateLeZero (rRate_nonneg_of_tendsto 1 hq.tendsto)

/-- `R`-superlinear convergence is equivalent to the existence of a nonnegative
majorant of every norm error that tends to zero, is eventually nonzero, and has
first-order `Q`-ratio tending to zero. -/
theorem rSuperlinearConvergenceTo_iff_exists_nonneg_qSuperlinearMajorant
    (x : ℕ → E) (xStar : E) :
    rSuperlinearConvergenceTo x xStar ↔
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQRatioConvergenceTo q 0 1 0 := by
  constructor
  · rintro ⟨hxTendsto, hR0⟩
    let root : ℕ → ℝ := fun k ↦ Real.rpow (‖x k - xStar‖) (rRateExponent 1 k)
    have hrootTendsto : Tendsto root atTop (nhds 0) := by
      -- The forward direction starts by converting `rRate 1 = 0` into vanishing root errors.
      simpa [root] using rootErrorRpow_tendsto_zero_of_rRate_one_eq_zero hxTendsto hR0
    have hgeomTendsto :
        Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1)) atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa [pow_succ', mul_comm, mul_left_comm, mul_assoc] using hpow.const_mul ((2 : ℝ)⁻¹)
    let g : ℕ → ℝ := fun k ↦ max (root k) (((2 : ℝ)⁻¹) ^ (k + 1))
    have hgTendsto : Tendsto g atTop (nhds 0) := by
      -- Add a geometric floor so the later majorant stays strictly positive.
      simpa [g] using hrootTendsto.max hgeomTendsto
    have hgNonneg : ∀ k : ℕ, 0 ≤ g k := by
      intro k
      exact le_trans (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)
    have hgLtOne : ∀ᶠ k in atTop, g k < 1 := by
      exact hgTendsto.eventually (Iio_mem_nhds zero_lt_one)
    rcases (eventually_atTop.1 hgLtOne) with ⟨N, hN⟩
    let B : ℝ := max 1 ((Finset.range (N + 1)).sup' (by simp) g)
    have hBge : ∀ n : ℕ, g n ≤ B := by
      intro n
      by_cases hn : n ≤ N
      · have hn_mem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
        have hsup :
            g n ≤ (Finset.range (N + 1)).sup' (by simp) g := by
          exact Finset.le_sup' g hn_mem
        exact le_trans hsup (le_max_right 1 _)
      · have hNn : N ≤ n := Nat.le_of_lt (lt_of_not_ge hn)
        exact le_trans (le_of_lt (hN n hNn)) (le_max_left 1 _)
    let b : ℕ → ℝ := fun k ↦ sSup (g '' Set.Ici k)
    have hbBdd : ∀ k : ℕ, BddAbove (g '' Set.Ici k) := by
      intro k
      refine ⟨B, ?_⟩
      intro y hy
      rcases hy with ⟨n, hn, rfl⟩
      exact hBge n
    have hbNonempty : ∀ k : ℕ, (g '' Set.Ici k).Nonempty := by
      intro k
      exact ⟨g k, ⟨k, (by simp : k ∈ Set.Ici k), rfl⟩⟩
    have hb_ge : ∀ {k n : ℕ}, k ≤ n → g n ≤ b k := by
      intro k n hkn
      exact le_csSup (hbBdd k) ⟨n, hkn, rfl⟩
    have hb_mono : Antitone b := by
      intro k l hkl
      have hsubset : g '' Set.Ici l ⊆ g '' Set.Ici k := by
        intro y hy
        rcases hy with ⟨n, hn, rfl⟩
        exact ⟨n, le_trans hkl hn, rfl⟩
      refine csSup_le (hbNonempty l) ?_
      intro y hy
      exact le_csSup (hbBdd k) (hsubset hy)
    have hb_pos : ∀ k : ℕ, 0 < b k := by
      intro k
      have hfloor_le_g : ((2 : ℝ)⁻¹) ^ (k + 1) ≤ g k := by
        exact le_max_right _ _
      have hfloor_le_b : ((2 : ℝ)⁻¹) ^ (k + 1) ≤ b k := le_trans hfloor_le_g (hb_ge le_rfl)
      exact lt_of_lt_of_le (by positivity) hfloor_le_b
    have hbTendsto : Tendsto b atTop (nhds 0) := by
      refine Metric.tendsto_atTop.2 ?_
      intro ε hε
      have hhalf : 0 < ε / 2 := by linarith
      have hgHalf : ∀ᶠ k in atTop, g k < ε / 2 :=
        hgTendsto.eventually (Iio_mem_nhds hhalf)
      rcases (eventually_atTop.1 hgHalf) with ⟨M, hM⟩
      refine ⟨M, ?_⟩
      intro n hn
      have hb_le_half : b n ≤ ε / 2 := by
        refine csSup_le (hbNonempty n) ?_
        intro y hy
        rcases hy with ⟨m, hm, rfl⟩
        exact (hM m (le_trans hn hm)).le
      have hb_nonneg : 0 ≤ b n := le_of_lt (hb_pos n)
      have hb_lt : b n < ε := lt_of_le_of_lt hb_le_half (by linarith)
      simpa [Real.dist_eq, abs_of_nonneg hb_nonneg] using hb_lt
    let q : ℕ → ℝ := fun k ↦ b k ^ (k + 1)
    have hqMajorant : IsNonnegErrorMajorant x xStar q := by
      constructor
      · intro k
        exact pow_nonneg (le_of_lt (hb_pos k)) _
      · intro k
        -- Convert the tail-envelope bound on the root sequence back to the original error norm.
        have hroot_le_b : root k ≤ b k := by
          exact le_trans (le_max_left _ _) (hb_ge le_rfl)
        have hnorm_le :
            ‖x k - xStar‖ ≤ b k ^ ((k + 1 : ℝ)) := by
          have hroot_le_b' : Real.rpow (‖x k - xStar‖) ((k + 1 : ℝ)⁻¹) ≤ b k := by
            simpa [root, rRateExponent_eq, one_div] using hroot_le_b
          exact
            (Real.rpow_inv_le_iff_of_pos
              (norm_nonneg _) (le_of_lt (hb_pos k)) (by positivity)).1 hroot_le_b'
        calc
          ‖x k - xStar‖ ≤ b k ^ (((k + 1 : ℕ) : ℝ)) := by
                simpa [Nat.cast_add] using hnorm_le
          _ = b k ^ (k + 1 : ℕ) := by rw [Real.rpow_natCast]
          _ = q k := by rfl
    have hqTendsto : Tendsto q atTop (nhds 0) := by
      have hbLtOne : ∀ᶠ k in atTop, b k < 1 :=
        hbTendsto.eventually (Iio_mem_nhds zero_lt_one)
      have hqLe :
          ∀ᶠ k in atTop, q k ≤ b k := by
        filter_upwards [hbLtOne] with k hk
        have hb_nonneg : 0 ≤ b k := le_of_lt (hb_pos k)
        have hpow :
            b k ^ (((k + 1 : ℕ) : ℝ)) ≤ b k := by
          simpa [Nat.cast_add] using
            (Real.rpow_le_self_of_le_one hb_nonneg hk.le
              (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))))
        calc
          q k = b k ^ (k + 1 : ℕ) := by rfl
          _ = b k ^ (((k + 1 : ℕ) : ℝ)) := by rw [← Real.rpow_natCast]
          _ ≤ b k := hpow
      exact
        squeeze_zero'
          (Eventually.of_forall fun k ↦ pow_nonneg (le_of_lt (hb_pos k)) _)
          hqLe hbTendsto
    have hqEventuallyNe : ∀ᶠ k in atTop, q k ≠ 0 := by
      exact Eventually.of_forall fun k ↦ by
        exact (pow_pos (hb_pos k) _).ne'
    have hqRatioLe : ∀ k : ℕ, qErrorRatio q 0 1 k ≤ b (k + 1) := by
      intro k
      have hb_nonneg : 0 ≤ b k := le_of_lt (hb_pos k)
      have hb_succ_nonneg : 0 ≤ b (k + 1) := le_of_lt (hb_pos (k + 1))
      have hq_nonneg : 0 ≤ q k := by positivity
      have hq_succ_nonneg : 0 ≤ q (k + 1) := by positivity
      have hmono : b (k + 1) ≤ b k := hb_mono (Nat.le_succ k)
      have hpow_le :
          b (k + 1) ^ (k + 1) ≤ b k ^ (k + 1) := by
        exact pow_le_pow_left₀ hb_succ_nonneg hmono (k + 1)
      have hnum_le :
          b (k + 1) ^ (k + 2) ≤ b (k + 1) * b k ^ (k + 1) := by
        calc
          b (k + 1) ^ (k + 2) = b (k + 1) * b (k + 1) ^ (k + 1) := by rw [pow_succ']
          _ ≤ b (k + 1) * b k ^ (k + 1) := by
                gcongr
      have hden_pos : 0 < b k ^ (k + 1) := pow_pos (hb_pos k) _
      have hratioEq : qErrorRatio q 0 1 k = q (k + 1) / q k := by
        rw [qErrorRatio_apply]
        have hqk_nonneg : 0 ≤ q k := pow_nonneg (le_of_lt (hb_pos k)) _
        have hqk1_nonneg : 0 ≤ q (k + 1) := pow_nonneg (le_of_lt (hb_pos (k + 1))) _
        simp [abs_of_nonneg hqk_nonneg, abs_of_nonneg hqk1_nonneg]
      calc
        qErrorRatio q 0 1 k = b (k + 1) ^ (k + 2) / b k ^ (k + 1) := by
          simpa [q] using hratioEq
        _ ≤ b (k + 1) := by
          exact
            (div_le_iff₀ hden_pos).2 <|
              by
                simpa [pow_succ', mul_assoc, mul_left_comm, mul_comm] using hnum_le
    have hqRatioTendsto : Tendsto (qErrorRatio q 0 1) atTop (nhds 0) := by
      have hbShift : Tendsto (fun k : ℕ ↦ b (k + 1)) atTop (nhds 0) :=
        hbTendsto.comp (Filter.tendsto_add_atTop_nat 1)
      have hratioNonneg :
          ∀ᶠ k in atTop, 0 ≤ qErrorRatio q 0 1 k := by
        exact Eventually.of_forall fun k ↦ by
          rw [qErrorRatio_apply]
          exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      exact squeeze_zero' hratioNonneg (Eventually.of_forall hqRatioLe) hbShift
    refine ⟨q, hqMajorant, ?_⟩
    exact
      { tendsto := hqTendsto
        eventually_ne := hqEventuallyNe
        ratio_tendsto := hqRatioTendsto }
  · rintro ⟨q, hqMajorant, hqRatio⟩
    refine ⟨?_, ?_⟩
    · exact hqMajorant.tendsto hqRatio.tendsto
    · have hxTendsto : Tendsto x atTop (nhds xStar) :=
          hqMajorant.tendsto hqRatio.tendsto
      have hqNonneg : ∀ k : ℕ, 0 ≤ q k := hqMajorant.1
      have hxRate : rRate 1 x xStar ≤ rRate 1 q 0 :=
        hqMajorant.rRate_le hqRatio.tendsto
      have hqRate : rRate 1 q 0 = 0 :=
        rRate_one_eq_zero_of_nonneg_hasQRatioConvergenceTo_zero hqNonneg hqRatio
      have hxRateLeZero : rRate 1 x xStar ≤ 0 := by simpa [hqRate] using hxRate
      exact le_antisymm hxRateLeZero (rRate_nonneg_of_tendsto 1 hxTendsto)

/-- Convergence to `xStar` with second `R`-rate below one is equivalent to
the existence of a nonnegative majorant of every norm error converging
`Q`-quadratically to zero. -/
theorem rAtLeastQuadraticConvergenceTo_iff_exists_nonneg_qQuadraticMajorant
    (x : ℕ → E) (xStar : E) :
    rAtLeastQuadraticConvergenceTo x xStar ↔
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQQuadraticConvergenceTo q 0 := by
  constructor
  · rintro ⟨hxTendsto, hRlt⟩
    obtain ⟨β, hβ0, hRβ, hβ1⟩ : ∃ β : ℝ, 0 < β ∧ rRate 2 x xStar < β ∧ β < 1 := by
      have hmax : max 0 (rRate 2 x xStar) < 1 := by
        exact max_lt_iff.mpr ⟨zero_lt_one, hRlt⟩
      obtain ⟨β, hβleft, hβ1⟩ := exists_between hmax
      refine ⟨β, lt_of_le_of_lt (le_max_left _ _) hβleft, ?_, hβ1⟩
      exact lt_of_le_of_lt (le_max_right _ _) hβleft
    have hrootLimsup :
        Filter.limsup
            (fun k ↦ Real.rpow (‖x k - xStar‖) (rRateExponent 2 k))
            atTop < β := by
      simpa [rRate_eq_limsup] using hRβ
    have hxNorm :
        Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop (nhds 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hxTendsto
      exact hxTendsto
    have hrootBound :
        Filter.IsBoundedUnder
          (fun a b : ℝ ↦ a ≤ b)
          atTop
          (fun k ↦ Real.rpow (‖x k - xStar‖) (rRateExponent 2 k)) := by
      change
        ∃ b : ℝ,
          ∀ᶠ k in atTop, Real.rpow (‖x k - xStar‖) (rRateExponent 2 k) ≤ b
      refine ⟨1, ?_⟩
      have hltOne : ∀ᶠ k in atTop, ‖x k - xStar‖ < 1 :=
        hxNorm.eventually (Iio_mem_nhds zero_lt_one)
      filter_upwards [hltOne] with k hk
      exact Real.rpow_le_one (norm_nonneg _) hk.le (rRateExponent_nonneg 2 k)
    have hrootEvent :
        ∀ᶠ k in atTop,
          Real.rpow (‖x k - xStar‖) (rRateExponent 2 k) < β :=
      eventually_lt_of_limsup_lt hrootLimsup hrootBound
    rcases (eventually_atTop.1 hrootEvent) with ⟨N, hN⟩
    let s : ℝ :=
      (Finset.range (N + 1)).sup' (by simp) (fun k ↦ ‖x k - xStar‖ / β ^ (2 ^ (k + 1 : ℕ)))
    let C : ℝ := max 1 s
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 s)
    refine ⟨fun k : ℕ ↦ C * β ^ (2 ^ (k + 1 : ℕ)), ?_⟩
    refine ⟨?_, HasQQuadraticConvergenceTo.scaledDyadicGeometric hC hβ0 hβ1⟩
    constructor
    · intro k
      positivity
    · intro k
      by_cases hk : k ≤ N
      · have hk_mem : k ∈ Finset.range (N + 1) := by
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
        have hs_le :
            ‖x k - xStar‖ / β ^ (2 ^ (k + 1 : ℕ)) ≤ s := by
          simpa only [s] using
            (Finset.le_sup' (fun j ↦ ‖x j - xStar‖ / β ^ (2 ^ (j + 1 : ℕ))) hk_mem :
              ‖x k - xStar‖ / β ^ (2 ^ (k + 1 : ℕ)) ≤
                (Finset.range (N + 1)).sup' (by simp)
                  (fun j ↦ ‖x j - xStar‖ / β ^ (2 ^ (j + 1 : ℕ))))
        have hβpow_pos : 0 < β ^ (2 ^ (k + 1 : ℕ)) := by
          exact pow_pos hβ0 _
        have hsC : s ≤ C := le_max_right 1 s
        calc
          ‖x k - xStar‖ ≤ s * β ^ (2 ^ (k + 1 : ℕ)) := by
            exact (div_le_iff₀ hβpow_pos).mp hs_le
          _ ≤ C * β ^ (2 ^ (k + 1 : ℕ)) := by
            gcongr
      · have hk_ge : N ≤ k := Nat.le_of_lt (lt_of_not_ge hk)
        have hrootk :
            Real.rpow (‖x k - xStar‖) (((2 : ℝ) ^ (k + 1 : ℕ))⁻¹) < β := by
          simpa [rRateExponent_eq] using hN k hk_ge
        have hnorm_lt : ‖x k - xStar‖ < β ^ (2 ^ (k + 1 : ℕ) : ℝ) := by
          exact
            (Real.rpow_inv_lt_iff_of_pos (norm_nonneg _) hβ0.le (by positivity)).1 hrootk
        calc
          ‖x k - xStar‖ ≤ β ^ ((2 ^ (k + 1 : ℕ) : ℕ) : ℝ) := by
            simpa using le_of_lt hnorm_lt
          _ = β ^ (2 ^ (k + 1 : ℕ)) := by rw [Real.rpow_natCast]
          _ = 1 * β ^ (2 ^ (k + 1 : ℕ)) := by ring
          _ ≤ C * β ^ (2 ^ (k + 1 : ℕ)) := by
            gcongr
            exact le_max_left 1 s
  · rintro ⟨q, hqMajorant, hqQuadratic⟩
    refine ⟨?_, ?_⟩
    · exact hqMajorant.tendsto hqQuadratic.tendsto
    · have hxRate : rRate 2 x xStar ≤ rRate 2 q 0 :=
        hqMajorant.rRate_le hqQuadratic.tendsto
      rcases hqMajorant with ⟨hqNonneg, _⟩
      have hqRate : rRate 2 q 0 < 1 :=
        rRate_two_lt_one_of_nonneg_hasQQuadraticConvergenceTo hqNonneg hqQuadratic
      exact lt_of_le_of_lt hxRate hqRate

/-- Exact `R`-quadratic convergence is equivalent to positivity of the second `R`-rate
and the existence of a nonnegative majorant of every norm error converging
`Q`-quadratically to zero. -/
theorem rQuadraticConvergenceTo_iff_exists_nonneg_qQuadraticMajorant
    (x : ℕ → E) (xStar : E) :
    rQuadraticConvergenceTo x xStar ↔
      (0 < rRate 2 x xStar ∧
        ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQQuadraticConvergenceTo q 0) := by
  constructor
  · intro hx
    have hAtLeast : rAtLeastQuadraticConvergenceTo x xStar := ⟨hx.1, hx.2.2⟩
    refine ⟨hx.2.1, ?_⟩
    exact (rAtLeastQuadraticConvergenceTo_iff_exists_nonneg_qQuadraticMajorant x xStar).1 hAtLeast
  · rintro ⟨hRpos, hq⟩
    rcases (rAtLeastQuadraticConvergenceTo_iff_exists_nonneg_qQuadraticMajorant x xStar).2 hq with
      ⟨hxTendsto, hxlt⟩
    exact ⟨hxTendsto, hRpos, hxlt⟩

/-- If the second `R`-rate is positive, conjoining that positivity with the
existence of a nonnegative `Q`-quadratic error majorant is equivalent to
the majorant existence condition alone. -/
@[simp] theorem rQuadraticConvergenceTo_iff_exists_nonneg_qQuadraticMajorant_aux
    {x : ℕ → E} {xStar : E} (hRpos : 0 < rRate 2 x xStar) :
    (0 < rRate 2 x xStar ∧
        ∃ q : ℕ → ℝ,
          IsNonnegErrorMajorant x xStar q ∧
          HasQQuadraticConvergenceTo q 0) ↔
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQQuadraticConvergenceTo q 0 :=
  and_iff_right hRpos

/-- The constant sequence at `xStar` has first `R`-rate zero. -/
private theorem rRate_one_const_eq_zero (xStar : E) :
    rRate (1 : RRateOrder) (fun _ : ℕ ↦ xStar) xStar = 0 :=
  rRate_const 1 xStar

/-- The constant sequence at `xStar` has second `R`-rate zero. -/
private theorem rRate_two_const_eq_zero (xStar : E) :
    rRate (2 : RRateOrder) (fun _ : ℕ ↦ xStar) xStar = 0 :=
  rRate_const 2 xStar

/-- The sequence `k ↦ (2⁻¹)^(k+1)` converges `Q`-linearly to zero. -/
private theorem geometricHalf_hasQLinearConvergenceTo_zero :
    HasQLinearConvergenceTo (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1)) 0 := by
  simpa only [one_mul] using
    HasQLinearConvergenceTo.scaledGeometric (C := 1) (β := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num) (by norm_num)

/-- The sequence `k ↦ (2⁻¹)^(2^(k+1))` converges `Q`-quadratically to zero. -/
private theorem dyadicGeometricHalf_hasQQuadraticConvergenceTo_zero :
    HasQQuadraticConvergenceTo (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (2 ^ (k + 1 : ℕ))) 0 := by
  simpa only [one_mul] using
    HasQQuadraticConvergenceTo.scaledDyadicGeometric (C := 1) (β := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num) (by norm_num)

/-- A constant sequence admits a nonnegative `Q`-linear error majorant,
but its zero first `R`-rate rules out exact `R`-linear convergence. -/
theorem not_rLinear_iff_qLinearMajorant_const
    (xStar : E) :
    ¬ (rLinearConvergenceTo (fun _ ↦ xStar) xStar ↔
        ∃ q : ℕ → ℝ,
          IsNonnegErrorMajorant (fun _ ↦ xStar) xStar q ∧
          HasQLinearConvergenceTo q 0) := by
  intro hExact
  -- The constant sequence admits an explicit geometric `Q`-linear majorant.
  have hMajorant :
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant (fun _ : ℕ ↦ xStar) xStar q ∧
        HasQLinearConvergenceTo q 0 := by
    refine ⟨fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1), ?_⟩
    refine ⟨?_, geometricHalf_hasQLinearConvergenceTo_zero⟩
    constructor
    · intro k
      positivity
    · intro k
      simp
  have hLinear : rLinearConvergenceTo (fun _ : ℕ ↦ xStar) xStar := hExact.mpr hMajorant
  -- But the constant sequence has `rRate 1 = 0`, so it cannot satisfy the strict positivity clause.
  rcases hLinear with ⟨_, hpos, _⟩
  rw [rRate_one_const_eq_zero xStar] at hpos
  exact (lt_irrefl 0) hpos

/-- Exact `R`-linear convergence to `xStar` supplies a nonnegative scalar
majorant of every norm error that converges `Q`-linearly to zero. -/
theorem rLinearConvergenceTo_imp_exists_nonneg_qLinearMajorant
    (x : ℕ → E) (xStar : E) :
    rLinearConvergenceTo x xStar →
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQLinearConvergenceTo q 0 :=
  fun hx ↦ ((rLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant x xStar).mp hx).2

/-- A constant sequence admits a nonnegative `Q`-quadratic error majorant,
but its zero second `R`-rate rules out exact `R`-quadratic convergence. -/
theorem not_rQuadratic_iff_qQuadraticMajorant_const
    (xStar : E) :
    ¬ (rQuadraticConvergenceTo (fun _ ↦ xStar) xStar ↔
        ∃ q : ℕ → ℝ,
          IsNonnegErrorMajorant (fun _ ↦ xStar) xStar q ∧
          HasQQuadraticConvergenceTo q 0) := by
  intro hExact
  -- The constant sequence admits an explicit dyadic-geometric `Q`-quadratic majorant.
  have hMajorant :
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant (fun _ : ℕ ↦ xStar) xStar q ∧
        HasQQuadraticConvergenceTo q 0 := by
    refine ⟨fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (2 ^ (k + 1 : ℕ)), ?_⟩
    refine ⟨?_, dyadicGeometricHalf_hasQQuadraticConvergenceTo_zero⟩
    constructor
    · intro k
      positivity
    · intro k
      simp
  have hQuadratic : rQuadraticConvergenceTo (fun _ : ℕ ↦ xStar) xStar := hExact.mpr hMajorant
  -- But the constant sequence has `rRate 2 = 0`, so it cannot satisfy the strict positivity clause.
  rcases hQuadratic with ⟨_, hpos, _⟩
  rw [rRate_two_const_eq_zero xStar] at hpos
  exact (lt_irrefl 0) hpos

/-- Exact `R`-quadratic convergence to `xStar` supplies a nonnegative scalar
majorant of every norm error that converges `Q`-quadratically to zero. -/
theorem rQuadraticConvergenceTo_imp_exists_nonneg_qQuadraticMajorant
    (x : ℕ → E) (xStar : E) :
    rQuadraticConvergenceTo x xStar →
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQQuadraticConvergenceTo q 0 :=
  fun hx ↦ ((rQuadraticConvergenceTo_iff_exists_nonneg_qQuadraticMajorant x xStar).mp hx).2

/-- A geometric tail bound `‖x (N + n) - xStar‖ ≤ K * β ^ n` with `β ∈ (0, 1)`
extends to a global nonnegative `Q`-linear majorant by padding the finite prefix. -/
theorem existsNonnegQLinearMajorant_of_tailGeometricBound
    (x : ℕ → E) (xStar : E) {N : ℕ} {K β : ℝ}
    (_hK : 0 ≤ K)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (htail : ∀ n : ℕ, ‖x (N + n) - xStar‖ ≤ K * β ^ n) :
    ∃ q : ℕ → ℝ, IsNonnegErrorMajorant x xStar q ∧ HasQLinearConvergenceTo q 0 := by
  let A : ℝ := K / β ^ (N + 1)
  let C0 : ℝ := (Finset.range (N + 1)).sup' (by simp) (fun j ↦ ‖x j - xStar‖ / β ^ (j + 1))
  let C : ℝ := max 1 (max A C0)
  let q : ℕ → ℝ := fun k ↦ C * β ^ (k + 1)
  have hC : 0 < C := by
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 (max A C0))
  have hA_le : A ≤ C := by
    exact le_trans (le_max_left A C0) (le_max_right 1 (max A C0))
  have hC0_le : C0 ≤ C := by
    exact le_trans (le_max_right A C0) (le_max_right 1 (max A C0))
  have hprefix_bound :
      ∀ k : ℕ, k ≤ N → ‖x k - xStar‖ ≤ C * β ^ (k + 1) := by
    intro k hk
    have hk_mem : k ∈ Finset.range (N + 1) := by
      simpa using Nat.lt_succ_of_le hk
    have hk_sup :
        ‖x k - xStar‖ / β ^ (k + 1) ≤ C0 := by
      exact Finset.le_sup' (f := fun j ↦ ‖x j - xStar‖ / β ^ (j + 1)) hk_mem
    have hk_pow_pos : 0 < β ^ (k + 1) := by
      exact pow_pos hβ0 _
    have hkC0 :
        ‖x k - xStar‖ ≤ C0 * β ^ (k + 1) := by
      exact (div_le_iff₀ hk_pow_pos).mp hk_sup
    calc
      ‖x k - xStar‖ ≤ C0 * β ^ (k + 1) := hkC0
      _ ≤ C * β ^ (k + 1) := by
            gcongr
  have htail_bound :
      ∀ k : ℕ, N ≤ k → ‖x k - xStar‖ ≤ A * β ^ (k + 1) := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hβpow_pos : 0 < β ^ (N + 1) := by
      exact pow_pos hβ0 _
    have hAeq :
        A * β ^ (N + n + 1) = K * β ^ n := by
      dsimp [A]
      rw [show N + n + 1 = (N + 1) + n by omega, pow_add]
      field_simp [hβpow_pos.ne']
      ring
    calc
      ‖x (N + n) - xStar‖ ≤ K * β ^ n := htail n
      _ = A * β ^ (N + n + 1) := hAeq.symm
  have hmajorant : IsNonnegErrorMajorant x xStar q := by
    refine ⟨?_, ?_⟩
    · -- The padded geometric witness is pointwise nonnegative.
      intro k
      exact mul_nonneg hC.le (pow_nonneg hβ0.le _)
    · intro k
      by_cases hk : k ≤ N
      · -- The finite prefix is absorbed into the padding constant `C`.
        exact hprefix_bound k hk
      · -- The explicit tail estimate is rescaled to the global geometric template.
        have hNk : N ≤ k := le_of_not_ge hk
        calc
          ‖x k - xStar‖ ≤ A * β ^ (k + 1) := htail_bound k hNk
          _ ≤ C * β ^ (k + 1) := by
                gcongr
  exact
    ⟨q, hmajorant,
      HasQLinearConvergenceTo.scaledGeometric hC hβ0 hβ1⟩

/-- Eventual linear contraction gives a global nonnegative `Q`-linear majorant
of the norm errors. -/
theorem existsNonnegQLinearMajorant_of_hasEventuallyLinearConvergenceTo
    (x : ℕ → E) (xStar : E) (hLinear : HasEventuallyLinearConvergenceTo x xStar) :
    ∃ q : ℕ → ℝ, IsNonnegErrorMajorant x xStar q ∧ HasQLinearConvergenceTo q 0 := by
  rcases hLinear.eventualContraction with ⟨c, hc, hcontract⟩
  rcases eventually_atTop.1 hcontract with ⟨N, hN⟩
  have hc0 : 0 < c := hc.1
  have htail :
      ∀ n : ℕ, ‖x (N + n) - xStar‖ ≤ ‖x N - xStar‖ * c ^ n := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ihn =>
        have hstep :
            ‖x (N + n + 1) - xStar‖ ≤ c * ‖x (N + n) - xStar‖ := by
          simpa [Nat.add_assoc] using hN (N + n) (Nat.le_add_right N n)
        calc
          ‖x (N + n + 1) - xStar‖ ≤ c * ‖x (N + n) - xStar‖ := hstep
          _ ≤ c * (‖x N - xStar‖ * c ^ n) := by
                gcongr
          _ = ‖x N - xStar‖ * c ^ (n + 1) := by
                rw [pow_succ']
                ring
  exact existsNonnegQLinearMajorant_of_tailGeometricBound x xStar
    (norm_nonneg _) hc0 hc.2 htail
