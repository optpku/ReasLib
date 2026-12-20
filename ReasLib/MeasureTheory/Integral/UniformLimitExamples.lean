/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.OneVariable.Darboux
public import ReasLib.MeasureTheory.Integral.UniformConvergence
public import ReasLib.Analysis.SpecificLimits.FunctionSequences
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.IntervalCases

/-!
# Limits and integration on the unit interval

Shrinking triangular pulses converge pointwise to zero on `[0, 1]`, while
each pulse has Riemann and Lebesgue integral `1 / 2` on that interval. The
module also applies uniform convergence to sine perturbations of the identity,
whose interval integrals converge to the integral of the identity, `1 / 2`.
-/

@[expose] public section


section

open Filter MeasureTheory
open scoped Topology BigOperators

noncomputable section

/-- The shrinking pulse equals `(n + 1) * (1 - (n + 1) * x)` when `x ≠ 0` and `x < 1 / (n + 1)`, and zero elsewhere. -/
def Real.shrinkingMassSeq (n : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0
  else
    if x < (1 : ℝ) / (Nat.succ n) then
      (Nat.succ n : ℝ) - (Nat.succ n : ℝ) ^ 2 * x
    else 0

private lemma affine_riemannIntegral {k d : ℝ} (hd : 0 ≤ d)
    (h : RiemannIntegrableOn (fun x => k - k ^ 2 * x) 0 d) :
    riemannIntegral (fun x => k - k ^ 2 * x) 0 d h = k * d - k ^ 2 * d ^ 2 / 2 := by
  let A (x : ℝ) := k * x - k ^ 2 * x ^ 2 / 2
  let f (x : ℝ) := k - k ^ 2 * x
  have hanti : Antitone f := fun x y hxy => sub_le_sub_left
    (mul_le_mul_of_nonneg_left hxy (sq_nonneg k)) _
  have bounds (P : IntervalPartition 0 d) :
      lowerDarbouxSum f P ≤ A d ∧ A d ≤ upperDarbouxSum f P := by
    have hsum : (∑ i : Fin P.n, (A (P.points i.succ) - A (P.points i.castSucc))) = A d := by
      let u (i : ℕ) := A (P.points ⟨min i P.n, Nat.lt_succ_of_le (min_le_right _ _)⟩)
      calc
        _ = ∑ i : Fin P.n, (u ((i : ℕ) + 1) - u i) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [u, Nat.min_eq_left (Nat.succ_le_of_lt i.isLt), Nat.min_eq_left i.isLt.le]
          rfl
        _ = ∑ i ∈ Finset.range P.n, (u (i + 1) - u i) :=
          Fin.sum_univ_eq_sum_range (f := fun i => u (i + 1) - u i) (n := P.n)
        _ = u P.n - u 0 := Finset.sum_range_sub u P.n
        _ = A d := by
          simp [u, P.right_eq, P.left_eq, A]
    rw [← hsum]
    constructor
    · refine Finset.sum_le_sum fun i _ => ?_
      have hxy := P.mono.monotone (Fin.castSucc_lt_succ (i := i)).le
      have ht : lowerTag f P i ≤ f (P.points i.succ) := by
        refine csInf_le (s := f '' Set.Icc (P.points i.castSucc) (P.points i.succ))
          ?_ ⟨_, ⟨hxy, le_rfl⟩, rfl⟩
        exact ⟨f (P.points i.succ), by
          rintro _ ⟨x, hx, rfl⟩
          exact hanti hx.2⟩
      refine (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hxy)).trans ?_
      dsimp [A, f, IntervalPartition.delta]
      nlinarith [mul_nonneg (sq_nonneg k)
        (sq_nonneg (P.points i.succ - P.points i.castSucc))]
    · refine Finset.sum_le_sum fun i _ => ?_
      have hxy := P.mono.monotone (Fin.castSucc_lt_succ (i := i)).le
      have ht : f (P.points i.castSucc) ≤ upperTag f P i := by
        refine le_csSup (s := f '' Set.Icc (P.points i.castSucc) (P.points i.succ))
          ?_ ⟨_, ⟨le_rfl, hxy⟩, rfl⟩
        exact ⟨f (P.points i.castSucc), by
          rintro _ ⟨x, hx, rfl⟩
          exact hanti hx.1⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hxy))
      dsimp [A, f, IntervalPartition.delta]
      nlinarith [mul_nonneg (sq_nonneg k)
        (sq_nonneg (P.points i.succ - P.points i.castSucc))]
  obtain ⟨P⟩ := intervalPartition_nonempty hd
  rw [riemannIntegral_eq_lowerDarbouxIntegral]
  apply le_antisymm
  · apply csSup_le (s := Set.range fun Q : IntervalPartition 0 d => lowerDarbouxSum f Q)
      ⟨_, ⟨P, rfl⟩⟩
    rintro _ ⟨Q, rfl⟩
    exact (bounds Q).1
  · rw [h.2]
    apply le_csInf (s := Set.range fun Q : IntervalPartition 0 d => upperDarbouxSum f Q)
      ⟨_, ⟨P, rfl⟩⟩
    rintro _ ⟨Q, rfl⟩
    exact (bounds Q).2

/-- Each shrinking pulse is Darboux Riemann integrable over the unit interval
and has integral one half. -/
lemma Real.riemannIntegral_shrinkingMassSeq (n : ℕ) :
    ∃ h : RiemannIntegrableOn (Real.shrinkingMassSeq n) 0 1,
      riemannIntegral (Real.shrinkingMassSeq n) 0 1 h = 1 / 2 := by
  let k : ℝ := Nat.succ n
  let d : ℝ := 1 / k
  let g (x : ℝ) := k - k ^ 2 * x
  let f (x : ℝ) := if x < d then g x else 0
  have hk : 0 < k := by dsimp [k]; positivity
  have hk1 : 1 ≤ k := by dsimp [k]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hd : 0 < d := one_div_pos.mpr hk
  have hd1 : d ≤ 1 := (div_le_one hk).2 hk1
  have hgd : g d = 0 := by
    dsimp [g, d]
    field_simp [hk.ne'] <;> ring
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hcont : Continuous f := by
    apply Continuous.if (p := fun x => x < d) _ hg continuous_const
    intro x hx
    change x ∈ frontier (Set.Iio d) at hx
    rw [frontier_Iio, Set.mem_singleton_iff] at hx
    simpa [hx] using hgd
  have haf : ∀ x ∈ Set.Icc 0 d, f x = g x := by
    intro x hx
    rcases hx.2.lt_or_eq with h | rfl
    · simp [f, h]
    · simp [f, hgd]
  have hzero : ∀ x ∈ Set.Icc d 1, f x = 0 := by
    intro x hx
    simp [f, not_lt_of_ge hx.1]
  have hgval (h : RiemannIntegrableOn g 0 d) : riemannIntegral g 0 d h = 1 / 2 := by
    rw [affine_riemannIntegral hd.le h]
    dsimp [d]
    field_simp
    <;> ring
  have hf := hcont.continuousOn.riemannIntegrableOn (a := (0 : ℝ)) (b := 1)
  have hval : riemannIntegral f 0 1 hf = 1 / 2 := by
    rcases hd1.lt_or_eq with hdlt | heq
    · obtain ⟨hl, hr, hsplit⟩ := riemannIntegral_add_adjacent_intervals hd hdlt hf
      obtain ⟨_, hleft⟩ := riemannIntegral_congr_on_Icc haf hg.continuousOn.riemannIntegrableOn
      obtain ⟨_, hright⟩ := riemannIntegral_eq_zero_of_zero_on_Icc hdlt.le hzero
      rw [hsplit, hleft, hgval, hright, add_zero]
    · obtain ⟨_, hleft⟩ := riemannIntegral_congr_on_Icc haf hg.continuousOn.riemannIntegrableOn
      have hleft' : ∃ h : RiemannIntegrableOn f 0 d, riemannIntegral f 0 d h = 1 / 2 :=
        ⟨_, hleft.trans (hgval _)⟩
      rw [heq] at hleft'
      obtain ⟨_, h⟩ := hleft'
      exact h
  obtain ⟨h, hI⟩ := _root_.riemannIntegral_congr_off_finite
    (S := ({0} : Set ℝ)) hf (Set.finite_singleton 0) (g := Real.shrinkingMassSeq n) (by
      intro x hx
      have hx0 : x ≠ 0 := by simpa using hx.2
      simp [Real.shrinkingMassSeq, f, g, d, k, hx0])
  exact ⟨h, hI.trans hval⟩

/-- Each shrinking pulse has Lebesgue interval integral one half over the unit interval. -/
lemma Real.intervalIntegral_shrinkingMassSeq (n : ℕ) :
    ∫ x in (0)..1, Real.shrinkingMassSeq n x = (1 : ℝ) / 2 := by
  set N : ℝ := (Nat.succ n : ℝ)
  set c : ℝ := (1 : ℝ) / N
  have hN : N ≠ 0 := by
    have hN' : (Nat.succ n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero n)
    simpa [N] using hN'
  let g : ℝ → ℝ := fun x => if x < c then N - N ^ 2 * x else 0
  have h_eq_integral :
      ∫ x in (0)..1, Real.shrinkingMassSeq n x = ∫ x in (0)..1, g x := by
    have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
      simp [ae_iff, measure_singleton]
    have h_ae :
        ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
          Real.shrinkingMassSeq n x = g x := by
      refine hne.mono ?_
      intro x hx _hxIcc
      simp [Real.shrinkingMassSeq, g, hx, N, c]
    exact intervalIntegral.integral_congr_ae h_ae
  have hc0 : (0 : ℝ) ≤ c := by
    have hNpos : (0 : ℝ) < N := by
      have hNpos' : (0 : ℝ) < (Nat.succ n : ℝ) := by
        exact_mod_cast (Nat.succ_pos n)
      simpa [N] using hNpos'
    exact one_div_nonneg.mpr (le_of_lt hNpos)
  have hc1 : c ≤ (1 : ℝ) := by
    have hN1 : (1 : ℝ) ≤ N := by
      simp [N]
    have h : (1 : ℝ) / N ≤ (1 : ℝ) / (1 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hN1
    simpa [c] using h
  have h_eq_on_left :
      Set.EqOn g (fun x => N - N ^ 2 * x) (Set.uIoc (0 : ℝ) c) := by
    intro x hx
    have hx' : x ∈ Set.Ioc (0 : ℝ) c := by
      simpa [Set.uIoc_of_le hc0] using hx
    have hxle : x ≤ c := hx'.2
    have hxlt_or_eq : x < c ∨ x = c := lt_or_eq_of_le hxle
    cases hxlt_or_eq with
    | inl hlt =>
        simp [g, hlt]
    | inr hEq =>
        subst hEq
        have hcalc : N - N ^ 2 * c = 0 := by
          simp [c]
          field_simp [hN]
          ring_nf
        calc
          g c = 0 := by simp [g]
          _ = N - N ^ 2 * c := by
            symm
            exact hcalc
  have h_eq_on_right :
      Set.EqOn g (fun _x => (0 : ℝ)) (Set.uIoc c 1) := by
    intro x hx
    have hx' : x ∈ Set.Ioc c (1 : ℝ) := by
      simpa [Set.uIoc_of_le hc1] using hx
    have hxge : c ≤ x := le_of_lt hx'.1
    have hxlt : ¬ x < c := not_lt.mpr hxge
    simp [g, hxlt]
  have h_lin_int : IntervalIntegrable (fun x => N - N ^ 2 * x) volume (0 : ℝ) c := by
    have hcont : Continuous (fun x => N - N ^ 2 * x) := by
      fun_prop
    simpa using (hcont.intervalIntegrable (a := (0 : ℝ)) (b := c))
  have h0 : IntervalIntegrable g volume (0 : ℝ) c := by
    exact (intervalIntegrable_congr (f := g)
      (g := fun x => N - N ^ 2 * x) h_eq_on_left).2 h_lin_int
  have h_const_int : IntervalIntegrable (fun _x => (0 : ℝ)) volume c 1 := by
    simp
  have h1 : IntervalIntegrable g volume c 1 := by
    exact (intervalIntegrable_congr (f := g)
      (g := fun _x => (0 : ℝ)) h_eq_on_right).2 h_const_int
  have h_int_left : ∫ x in (0 : ℝ)..c, g x = (1 : ℝ) / 2 := by
    have h_lin : ∫ x in (0 : ℝ)..c, g x =
        ∫ x in (0 : ℝ)..c, (N - N ^ 2 * x) := by
      refine intervalIntegral.integral_congr_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro x hx
      exact h_eq_on_left hx
    have h_lin_val :
        ∫ x in (0 : ℝ)..c, (N - N ^ 2 * x) = (1 : ℝ) / 2 := by
      have h1' : IntervalIntegrable (fun _x : ℝ => N) volume (0 : ℝ) c := by
        simp
      have h2' : IntervalIntegrable (fun x : ℝ => N ^ 2 * x) volume (0 : ℝ) c := by
        have hcont : Continuous (fun x : ℝ => N ^ 2 * x) := by
          fun_prop
        simpa using (hcont.intervalIntegrable (a := (0 : ℝ)) (b := c))
      calc
        ∫ x in (0 : ℝ)..c, (N - N ^ 2 * x)
            = (∫ x in (0 : ℝ)..c, (N : ℝ)) - ∫ x in (0 : ℝ)..c, (N ^ 2 * x) := by
              simpa using (intervalIntegral.integral_sub h1' h2')
        _ = (c - 0) * N - (N ^ 2) * ((c ^ 2 - 0 ^ 2) / 2) := by
              have h_int : ∫ x in (0 : ℝ)..c, N ^ 2 * x = N ^ 2 * (c ^ 2 / 2) := by
                calc
                  ∫ x in (0 : ℝ)..c, N ^ 2 * x = (N ^ 2) * ∫ x in (0 : ℝ)..c, x := by
                    simpa using
                      (intervalIntegral.integral_const_mul (μ := volume)
                        (a := (0 : ℝ)) (b := c)
                        (r := (N ^ 2)) (f := fun x => x))
                  _ = N ^ 2 * (c ^ 2 / 2) := by
                    simp [integral_id]
              simp [h_int]
        _ = (1 : ℝ) / 2 := by
              simp [c]
              field_simp [hN]
              ring
    simpa [h_lin] using h_lin_val
  have h_int_right : ∫ x in c..1, g x = (0 : ℝ) := by
    calc
      ∫ x in c..1, g x = ∫ x in c..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        refine Filter.Eventually.of_forall ?_
        intro x hx
        exact h_eq_on_right hx
      _ = 0 := by simp
  have h_split :
      ∫ x in (0 : ℝ)..1, g x =
        (∫ x in (0 : ℝ)..c, g x) + ∫ x in c..1, g x := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals h0 h1
  calc
    ∫ x in (0 : ℝ)..1, Real.shrinkingMassSeq n x
        = ∫ x in (0 : ℝ)..1, g x := h_eq_integral
    _ = (∫ x in (0 : ℝ)..c, g x) + ∫ x in c..1, g x := h_split
    _ = (1 : ℝ) / 2 := by simp [h_int_left, h_int_right]

/-- The shrinking pulses converge pointwise to zero on the closed unit interval. -/
lemma Real.tendsto_shrinkingMassSeq_zero {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => Real.shrinkingMassSeq n x) atTop (𝓝 0) := by
  by_cases hx0 : x = 0
  · subst hx0
    have h_eq : ∀ n : ℕ, Real.shrinkingMassSeq n 0 = (0 : ℝ) := by
      intro n
      simp [Real.shrinkingMassSeq]
    refine (tendsto_congr h_eq).2 ?_
    simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hxpos
    have h_eventually : ∀ᶠ n in atTop, Real.shrinkingMassSeq n x = 0 := by
      refine (eventually_atTop.2 ?_)
      refine ⟨N, ?_⟩
      intro n hn
      have hpos : (0 : ℝ) < (Nat.succ N : ℝ) := by
        exact_mod_cast (Nat.succ_pos N)
      have hle : (Nat.succ N : ℝ) ≤ (Nat.succ n : ℝ) := by
        exact_mod_cast (Nat.succ_le_succ hn)
      have hdiv : 1 / (Nat.succ n : ℝ) ≤ 1 / (Nat.succ N : ℝ) :=
        one_div_le_one_div_of_le hpos hle
      have hxge : 1 / (Nat.succ n : ℝ) ≤ x := by
        refine le_trans hdiv ?_
        exact le_of_lt (by simpa using hN)
      have hxlt : ¬ x < (1 : ℝ) / (Nat.succ n) := not_lt.mpr hxge
      have hxlt' : ¬ x < (↑n + 1 : ℝ)⁻¹ := by
        simpa using hxlt
      simp [Real.shrinkingMassSeq, hx0, hxlt']
    refine (tendsto_congr' h_eventually).2 ?_
    simp

/-- The shrinking pulses converge pointwise to zero on the unit interval, while their Lebesgue interval integrals converge to one half. -/
theorem Real.shrinkingMassSeq_integral_limit_mismatch :
    Tendsto (fun n : ℕ => ∫ x in (0)..1, Real.shrinkingMassSeq n x)
      atTop (𝓝 ((1 : ℝ) / 2))
    ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun n : ℕ => Real.shrinkingMassSeq n x) atTop (𝓝 0))
    ∧ ((1 : ℝ) / 2 ≠ (∫ _ in (0)..1, (0 : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h_eq : ∀ n : ℕ,
        ∫ x in (0)..1, Real.shrinkingMassSeq n x = (1 : ℝ) / 2 := by
      intro n
      exact Real.intervalIntegral_shrinkingMassSeq n
    refine (tendsto_congr h_eq).2 ?_
    simp
  · intro x hx
    exact Real.tendsto_shrinkingMassSeq_zero (x := x) hx
  · simp

/-- Each sine perturbation of the identity is interval integrable on the unit interval. -/
lemma Real.intervalIntegrable_sinePerturbation (n : ℕ) :
    IntervalIntegrable
      (fun x : ℝ =>
        ((Nat.succ n : ℝ) * x + Real.sin ((Nat.succ n : ℝ) * x ^ 2)) /
          (Nat.succ n : ℝ))
      volume 0 1 := by
  have hcont : Continuous fun x : ℝ =>
      ((Nat.succ n : ℝ) * x + Real.sin ((Nat.succ n : ℝ) * x ^ 2)) /
        (Nat.succ n : ℝ) := by
    fun_prop
  simpa using (hcont.intervalIntegrable (a := (0 : ℝ)) (b := 1))

/-- The interval integral of the real identity function from zero to one is one half. -/
lemma intervalIntegral.integral_id_zero_one :
    ∫ x in (0 : ℝ)..1, x = (1 : ℝ) / 2 := by
  norm_num [integral_id]

/-- The interval integrals of the sine perturbations of the identity over the unit interval converge to one half. -/
theorem Real.tendsto_intervalIntegral_sinePerturbation :
    Tendsto (fun n : ℕ =>
      ∫ x in (0)..1,
        ((Nat.succ n : ℝ) * x + Real.sin ((Nat.succ n : ℝ) * x ^ 2))
          / (Nat.succ n : ℝ))
      atTop (𝓝 ((1 : ℝ) / 2)) := by
  have h := (intervalIntegral.integrable_and_tendsto_integral_of_tendstoUniformlyOn_Icc
    (by norm_num : (0 : ℝ) ≤ 1) Real.intervalIntegrable_sinePerturbation
    Real.tendstoUniformlyOn_sinePerturbation_Icc_zero_one).2
  simpa only [intervalIntegral.integral_id_zero_one] using h

end

end
