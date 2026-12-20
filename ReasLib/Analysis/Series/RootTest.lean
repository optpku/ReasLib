/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.Order.OrderClosed

/-!
# The root test for real series

The series indexed from one is absolutely summable if the roots
`|x (n + 1)|^(1/(n + 1))` are eventually bounded above and their limsup is less
than one. A real limsup greater than one implies divergence. The module also
turns bounds on roots into bounds on powers and shows that an infinite limsup
of term norms in the extended nonnegative reals precludes summability.

## References

* Jiří Lebl, *Basic Analysis I: Introduction to Real Analysis*, Section 2.6.
-/

@[expose] public section

open scoped BigOperators Topology

namespace Real

/-- A real series indexed from one is absolutely summable if its roots with exponent
`1 / (n + 1)` are eventually bounded above and have limsup less than one. -/
lemma root_test_abs_converges {x : ℕ → ℝ} {L : ℝ}
    (hlimsup :
      Filter.limsup (fun n : ℕ => Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ)))
        Filter.atTop = L) (hL : L < 1)
    (hbounded :
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ => Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ)))) :
    Summable (fun n => ‖x (n + 1)‖) := by
  let u : ℕ → ℝ := fun n =>
    Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ))
  have hbounded' : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u := by
    simpa [u] using hbounded
  have hlimsup' : Filter.limsup u Filter.atTop = L := by
    simpa [u] using hlimsup
  obtain ⟨r, hLr, hr1⟩ := exists_between hL
  have hL_nonneg : 0 ≤ L := by
    have h := limsup_nonneg_of_nonneg (u := u) (fun n => by
      exact Real.rpow_nonneg (abs_nonneg _) _)
    simpa [hlimsup'] using h
  have hr0 : 0 ≤ r := le_trans hL_nonneg (le_of_lt hLr)
  have hroot_ev : ∀ᶠ n in Filter.atTop, u n < r := by
    have hlimsup_lt : Filter.limsup u Filter.atTop < r := by
      simpa [hlimsup'] using hLr
    exact Filter.eventually_lt_of_limsup_lt hlimsup_lt hbounded'
  rcases (Filter.eventually_atTop.1 hroot_ev) with ⟨N, hN⟩
  have hbound : ∀ n ≥ N, ‖x (n + 1)‖ ≤ r ^ (n + 1) := by
    intro n hn
    have hroot_le : Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ)) ≤ r := by
      have hroot_le' : u n ≤ r := (hN n hn).le
      dsimp [u] at hroot_le'
      exact hroot_le'
    have hroot_le' : Real.rpow (|x (n + 1)|) (1 / ((n + 1 : ℕ) : ℝ)) ≤ r := by
      simpa [Nat.cast_add, Nat.cast_one] using hroot_le
    have habs :
        |x (n + 1)| ≤ r ^ (n + 1) := by
      have hr_nonneg : 0 ≤ r :=
        (Real.rpow_nonneg (abs_nonneg _) _).trans hroot_le'
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      simpa only [Real.rpow_natCast] using
        (Real.rpow_inv_le_iff_of_pos (abs_nonneg _) hr_nonneg hn_pos).mp
          (by simpa only [one_div] using! hroot_le')
    simpa [Real.norm_eq_abs] using! habs
  have hgeom : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_lt_one hr0 hr1
  have hgeom_tail : Summable (fun n : ℕ => r ^ (n + N + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => r ^ n) (N + 1)).2 hgeom
  have htail : Summable (fun n : ℕ => ‖x (n + N + 1)‖) := by
    refine Summable.of_nonneg_of_le
        (f := fun n : ℕ => r ^ (n + N + 1))
        (g := fun n : ℕ => ‖x (n + N + 1)‖) ?_ ?_ hgeom_tail
    · intro n
      exact norm_nonneg _
    · intro n
      have h := hbound (n + N) (Nat.le_add_left N n)
      simpa [add_assoc, add_comm, add_left_comm] using h
  exact (summable_nat_add_iff (f := fun n : ℕ => ‖x (n + 1)‖) N).1 htail

/-- A real series indexed from one is not summable if the limsup of the absolute
terms raised to `1 / (n + 1)` is greater than one. -/
lemma root_test_diverges {x : ℕ → ℝ} {L : ℝ}
    (hlimsup :
      Filter.limsup (fun n : ℕ => Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ)))
        Filter.atTop = L) (hL : 1 < L) :
    ¬ Summable (fun n => x (n + 1)) := by
  classical
  intro hsum
  let u : ℕ → ℝ := fun n =>
    Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ))
  have hlimsup' : Filter.limsup u Filter.atTop = L := by
    simpa [u] using hlimsup
  have hzero : Filter.Tendsto (fun n => x (n + 1)) Filter.atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have habs_lt : ∀ᶠ n in Filter.atTop, |x (n + 1)| < 1 :=
    by
      simpa using hzero.abs.eventually_lt_const (by norm_num : |(0 : ℝ)| < 1)
  obtain ⟨r, hr1, hrL⟩ := exists_between hL
  have hr0 : 0 ≤ r := zero_le_one.trans (le_of_lt hr1)
  have hco : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u := by
    refine Filter.IsCoboundedUnder.of_frequently_ge (a := 0) ?_
    exact Filter.Frequently.of_forall (fun n => by
      dsimp [u]
      exact Real.rpow_nonneg (abs_nonneg _) _)
  have hfreq : ∃ᶠ n in Filter.atTop, r < u n := by
    have : r < Filter.limsup u Filter.atTop := by
      simpa [hlimsup'] using hrL
    exact Filter.frequently_lt_of_lt_limsup hco this
  have hfreq_abs : ∃ᶠ n in Filter.atTop, 1 ≤ |x (n + 1)| := by
    refine hfreq.mono ?_
    intro n hn
    have hroot : Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ)) > r := by
      simpa [u] using hn
    have hroot' :
        Real.rpow (|x (n + 1)|) (1 / ((n + 1 : ℕ) : ℝ)) > r := by
      simpa [Nat.cast_add, Nat.cast_one] using hroot
    have hpow : r ^ (n + 1) < |x (n + 1)| := by
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      simpa only [Real.rpow_natCast] using
        (Real.lt_rpow_inv_iff_of_pos hr0 (abs_nonneg _) hn_pos).mp
          (by simpa only [one_div] using! hroot')
    have hpow1 : 1 ≤ r ^ (n + 1) := one_le_pow₀ (le_of_lt hr1)
    exact le_trans hpow1 (le_of_lt hpow)
  have hcontr : ∃ᶠ n : ℕ in Filter.atTop, False := by
    refine (hfreq_abs.and_eventually habs_lt).mono ?_
    intro n hn
    exact (not_lt_of_ge hn.1) hn.2
  exact (Filter.frequently_false Filter.atTop) hcontr

/-- For a summable real series, the limsup of the norms is finite. -/
lemma summable_limsup_ne_top {b : ℕ → ℝ} (hsum : Summable b) :
    Filter.limsup (fun n : ℕ => ENNReal.ofReal (‖b n‖)) Filter.atTop ≠ ⊤ := by
  have hlim : Filter.Tendsto b Filter.atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hsmall : ∀ᶠ n in Filter.atTop, |b n| < 1 :=
    by
      simpa using hlim.abs.eventually_lt_const (by norm_num : |(0 : ℝ)| < 1)
  have hle :
      ∀ᶠ n in Filter.atTop, ENNReal.ofReal (‖b n‖) ≤ (1 : ENNReal) := by
    filter_upwards [hsmall] with n hn
    have hnorm : ‖b n‖ < 1 := by
      simpa [Real.norm_eq_abs] using hn
    have hnorm' : ‖b n‖ ≤ 1 := le_of_lt hnorm
    have h := ENNReal.ofReal_le_ofReal hnorm'
    simpa using h
  have hlimsup_le :
      Filter.limsup (fun n : ℕ => ENNReal.ofReal (‖b n‖)) Filter.atTop ≤ (1 : ENNReal) :=
    Filter.limsup_le_of_le (f := Filter.atTop) (u := fun n => ENNReal.ofReal (‖b n‖))
      (a := (1 : ENNReal))
      (hf := Filter.isCoboundedUnder_le_of_le Filter.atTop
        (f := fun n => ENNReal.ofReal (‖b n‖)) (x := 0) (by intro n; exact bot_le))
      hle
  have hlt :
      Filter.limsup (fun n : ℕ => ENNReal.ofReal (‖b n‖)) Filter.atTop < (⊤ : ENNReal) :=
    lt_of_le_of_lt hlimsup_le (by simp)
  exact ne_of_lt hlt

/-- If the limsup of `‖b n‖` is infinite, then the series `∑ b n` diverges. -/
lemma limsup_infinite_not_summable {b : ℕ → ℝ}
    (h :
      Filter.limsup (fun n : ℕ => ENNReal.ofReal (‖b n‖)) Filter.atTop = ⊤) :
    ¬ Summable b := by
  intro hsum
  exact (summable_limsup_ne_top (b := b) hsum) (by simpa [h])


/-- Converting a nonnegative root bound into a power bound. -/
lemma rpow_inv_natCast_le_pow {a r : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : n ≠ 0)
    (h : Real.rpow a (1 / (n : ℝ)) ≤ r) : a ≤ r ^ n := by
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h (by positivity : (0 : ℝ) ≤ (n : ℝ))
  have hpow' : (Real.rpow a (1 / (n : ℝ))) ^ n ≤ r ^ n := by
    simpa [Real.rpow_natCast] using hpow
  calc
    a = (Real.rpow a (1 / (n : ℝ))) ^ n := by
      simpa [one_div] using (Real.rpow_inv_natCast_pow ha hn).symm
    _ ≤ r ^ n := hpow'

/-- A strict root lower bound gives a strict power lower bound. -/
lemma rpow_inv_natCast_lt_pow {a r : ℝ} {n : ℕ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hn : n ≠ 0)
    (h : Real.rpow a (1 / (n : ℝ)) > r) : r ^ n < a := by
  have hpow : r ^ n < (Real.rpow a (1 / (n : ℝ))) ^ n := by
    exact pow_lt_pow_left₀ (by simpa [gt_iff_lt] using h) hr hn
  calc
    r ^ n < (Real.rpow a (1 / (n : ℝ))) ^ n := hpow
    _ = a := by simpa [one_div] using (Real.rpow_inv_natCast_pow (x := a) (n := n) ha hn)

end Real
