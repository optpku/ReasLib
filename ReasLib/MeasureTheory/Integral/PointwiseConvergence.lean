/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Counterexamples to integration under pointwise convergence

Shrinking spikes on the unit interval and translating unit bumps on the real
line converge pointwise to zero while every term has integral one. The module
also gives a telescoping series of differences of consecutive interval
indicators. Its pointwise sum has integral one, while the series of its
termwise integrals is zero.
-/

@[expose] public section

open scoped Topology

namespace MeasureTheory

/-- The shrinking spike with height `2 * (n + 1)` on the closed interval
`[1 / (2 * (n + 1)), 1 / (n + 1)]`, and zero elsewhere. -/
noncomputable def spikeFunction (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ)) then
    2 * (n + 1 : ℝ)
  else
    0

/-- The shrinking spike is the indicator of its supporting interval multiplied by its height. -/
lemma spikeFunction_eq_indicator (n : ℕ) :
    spikeFunction n =
      Set.indicator (Set.Icc (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ)))
        (fun _ : ℝ => 2 * (n + 1 : ℝ)) := by
  funext x
  by_cases hx :
      x ∈ Set.Icc (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ))
  · simp [spikeFunction, Set.indicator, hx]
  · simp [spikeFunction, Set.indicator, hx]

/-- The shrinking spike has positive, ordered endpoints bounded above by one. -/
lemma spikeFunction_endpoints (n : ℕ) :
    (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) ∧
    1 / (2 * (n + 1 : ℝ)) ≤ 1 / (n + 1 : ℝ) ∧
    1 / (n + 1 : ℝ) ≤ (1 : ℝ) := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by
    exact_mod_cast (Nat.succ_pos n)
  have hpos : (0 : ℝ) < 2 * (n + 1 : ℝ) := by
    nlinarith
  have h_le : (n + 1 : ℝ) ≤ 2 * (n + 1 : ℝ) := by
    nlinarith
  have h1 : (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) := by
    exact one_div_pos.mpr hpos
  have h2 : 1 / (2 * (n + 1 : ℝ)) ≤ 1 / (n + 1 : ℝ) := by
    exact one_div_le_one_div_of_le hn h_le
  have h3 : 1 / (n + 1 : ℝ) ≤ (1 : ℝ) := by
    have h_one_le : (1 : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
    have hpos1 : (0 : ℝ) < (1 : ℝ) := by
      norm_num
    have h3' : 1 / (n + 1 : ℝ) ≤ 1 / (1 : ℝ) :=
      one_div_le_one_div_of_le hpos1 h_one_le
    simpa using h3'
  exact And.intro h1 (And.intro h2 h3)

/-- At every real point, the shrinking spikes are eventually zero. -/
lemma eventually_spikeFunction_eq_zero (x : ℝ) :
    (∀ᶠ n in Filter.atTop, spikeFunction n x = 0) := by
  by_cases hx : x ≤ 0
  · refine Filter.eventually_atTop.2 ?_
    refine ⟨0, ?_⟩
    intro n hn
    have hpos : (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) :=
      (spikeFunction_endpoints n).1
    have hxlt : x < 1 / (2 * (n + 1 : ℝ)) :=
      lt_of_le_of_lt hx hpos
    have hnot :
        x ∉ Set.Icc (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ)) := by
      intro hxmem
      exact (not_lt_of_ge hxmem.1) hxlt
    unfold spikeFunction
    exact ite_eq_right hnot
  · have hxpos : 0 < x := lt_of_not_ge hx
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hxpos
    refine Filter.eventually_atTop.2 ?_
    refine ⟨N, ?_⟩
    intro n hn
    have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by
      exact_mod_cast (Nat.succ_pos N)
    have hle : (N + 1 : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ hn)
    have hle_div : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le hNpos hle
    have hux : (1 / (n + 1 : ℝ)) < x := lt_of_le_of_lt hle_div hN
    have hnot :
        x ∉ Set.Icc (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ)) := by
      intro hxmem
      exact (not_lt_of_ge hxmem.2) hux
    unfold spikeFunction
    exact ite_eq_right hnot

/-- Every shrinking spike is Lebesgue interval integrable on the closed unit interval. -/
lemma intervalIntegrable_spikeFunction (n : ℕ) :
    IntervalIntegrable (spikeFunction n) (μ := MeasureTheory.volume) (0 : ℝ) 1 := by
  have h_eq := spikeFunction_eq_indicator n
  have hμ : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) ≠ (⊤ : ENNReal) := by
    simp
  have hconst :
      MeasureTheory.IntegrableOn (fun _ : ℝ => 2 * (n + 1 : ℝ))
        (Set.Ioc (0 : ℝ) 1) (MeasureTheory.volume) := by
    simpa using
      (MeasureTheory.integrableOn_const (μ := MeasureTheory.volume) (s := Set.Ioc (0 : ℝ) 1)
        (C := (2 * (n + 1 : ℝ))) (hs := hμ))
  have h_ind :
      MeasureTheory.IntegrableOn
        (Set.indicator (Set.Icc (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ)))
          (fun _ : ℝ => 2 * (n + 1 : ℝ)))
        (Set.Ioc (0 : ℝ) 1) (MeasureTheory.volume) :=
    MeasureTheory.IntegrableOn.indicator hconst measurableSet_Icc
  have h_int :
      MeasureTheory.IntegrableOn (spikeFunction n) (Set.Ioc (0 : ℝ) 1)
        (MeasureTheory.volume) := by
    simpa [h_eq] using h_ind
  have h0 : (0 : ℝ) ≤ (1 : ℝ) := by
    norm_num
  exact
    (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (f := spikeFunction n) (μ := MeasureTheory.volume) h0).2 h_int

/-- Every shrinking spike has integral one over the unit interval. -/
lemma intervalIntegral_spikeFunction (n : ℕ) :
    ∫ x in (0 : ℝ)..(1 : ℝ), spikeFunction n x = (1 : ℝ) := by
  let l : ℝ := 1 / (2 * (n + 1 : ℝ))
  let u : ℝ := 1 / (n + 1 : ℝ)
  have h_eq :
      spikeFunction n =
        Set.indicator (Set.Icc l u) (fun _ : ℝ => 2 * (n + 1 : ℝ)) := by
    simpa [l, u] using spikeFunction_eq_indicator n
  have hprops := spikeFunction_endpoints n
  have hl : (0 : ℝ) < l := by
    simpa [l, u] using hprops.1
  have hle : l ≤ u := by
    simpa [l, u] using hprops.2.1
  have hu : u ≤ (1 : ℝ) := by
    simpa [l, u] using hprops.2.2
  have hsubset : Set.Icc l u ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hl hx.1
    have hxle : x ≤ (1 : ℝ) := le_trans hx.2 hu
    exact And.intro hxpos hxle
  have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Icc l u = Set.Icc l u :=
    Set.inter_eq_right.mpr hsubset
  have h0 : (0 : ℝ) ≤ (1 : ℝ) := by
    norm_num
  calc
    ∫ x in (0 : ℝ)..(1 : ℝ), spikeFunction n x
        = ∫ x in Set.Ioc (0 : ℝ) 1, spikeFunction n x := by
            simpa using
              (intervalIntegral.integral_of_le (μ := MeasureTheory.volume)
                (f := spikeFunction n) (a := (0 : ℝ)) (b := (1 : ℝ)) h0)
    _ = ∫ x in Set.Ioc (0 : ℝ) 1,
          Set.indicator (Set.Icc l u) (fun _ : ℝ => 2 * (n + 1 : ℝ)) x := by
            simpa [h_eq]
    _ = ∫ x in Set.Ioc (0 : ℝ) 1 ∩ Set.Icc l u,
          (fun _ : ℝ => 2 * (n + 1 : ℝ)) x := by
            simpa using
              (MeasureTheory.setIntegral_indicator (μ := MeasureTheory.volume)
                (s := Set.Ioc (0 : ℝ) 1)
                (t := Set.Icc l u) (f := (fun _ : ℝ => 2 * (n + 1 : ℝ)))
                measurableSet_Icc)
    _ = ∫ x in Set.Icc l u, (fun _ : ℝ => 2 * (n + 1 : ℝ)) x := by
            simp [hinter]
    _ = (1 : ℝ) := by
            have hn : (n + 1 : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.succ_ne_zero n)
            have htwo : (2 : ℝ) ≠ 0 := by
              norm_num
            have h2 : (2 * (n + 1 : ℝ)) ≠ 0 := by
              exact mul_ne_zero htwo hn
            calc
              ∫ x in Set.Icc l u, (fun _ : ℝ => 2 * (n + 1 : ℝ)) x
                  = (MeasureTheory.volume.real (Set.Icc l u)) • (2 * (n + 1 : ℝ)) := by
                      simpa using
                        (MeasureTheory.setIntegral_const (μ := MeasureTheory.volume)
                          (s := Set.Icc l u)
                          (c := (2 * (n + 1 : ℝ))))
              _ = (u - l) * (2 * (n + 1 : ℝ)) := by
                      simp [Real.volume_real_Icc_of_le hle, smul_eq_mul]
              _ = (1 : ℝ) := by
                      simp [l, u]
                      field_simp [hn, h2]
                      ring_nf

/-- The shrinking spikes converge pointwise to zero and are interval integrable with integral one; their integrals converge to one, whereas the integral of their pointwise limit is zero. -/
theorem spikeFunction_pointwise_integral_counterexample :
    (∀ x : ℝ, Filter.Tendsto (fun n : ℕ => spikeFunction n x)
      Filter.atTop (𝓝 (0 : ℝ))) ∧
    (∀ n : ℕ,
      IntervalIntegrable (spikeFunction n) (μ := MeasureTheory.volume) (0 : ℝ) 1) ∧
    (∀ n : ℕ, ∫ x in (0 : ℝ)..(1 : ℝ), spikeFunction n x = (1 : ℝ)) ∧
    (∫ x in (0 : ℝ)..(1 : ℝ), (0 : ℝ)) = (0 : ℝ) ∧
    (Filter.Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..(1 : ℝ), spikeFunction n x)
        Filter.atTop (𝓝 (1 : ℝ))) ∧
    (1 : ℝ) ≠ (0 : ℝ) := by
  refine And.intro ?h_pointwise ?hrest
  · intro x
    have h_eventual := eventually_spikeFunction_eq_zero x
    have h_tendsto :
        Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds
    have h_eq :
        (fun n : ℕ => spikeFunction n x) =ᶠ[Filter.atTop] (fun _ : ℕ => (0 : ℝ)) :=
      h_eventual
    exact (Filter.tendsto_congr' h_eq).2 h_tendsto
  · refine And.intro ?h_integrable ?hrest2
    · intro n
      exact intervalIntegrable_spikeFunction n
    · refine And.intro ?h_integral ?hrest3
      · intro n
        exact intervalIntegral_spikeFunction n
      · refine And.intro ?h_zero ?hrest4
        · simp
        · refine And.intro ?h_tendsto ?h_ne
          · have hconst :
                (fun n : ℕ =>
                  ∫ x in (0 : ℝ)..(1 : ℝ), spikeFunction n x) =
                fun _ : ℕ => (1 : ℝ) := by
              funext n
              exact intervalIntegral_spikeFunction n
            have h_tendsto_const :
                Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (𝓝 (1 : ℝ)) :=
              tendsto_const_nhds
            simpa [hconst] using h_tendsto_const
          · norm_num

/-- The translating bump equal to one on the closed interval `[n, n + 1]` and zero elsewhere. -/
noncomputable def movingBump (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (n : ℝ) (n + 1) then 1 else 0

/-- The translating bump is the indicator of the closed interval `[n, n + 1]`. -/
lemma movingBump_eq_indicator (n : ℕ) :
    movingBump n = (Set.Icc (n : ℝ) (n + 1)).indicator (1 : ℝ → ℝ) := by
  funext x
  by_cases hx : x ∈ Set.Icc (n : ℝ) (n + 1)
  · simp [movingBump, hx]
  · simp [movingBump, hx]

/-- At every real point, the translating bumps are eventually equal to zero. -/
lemma eventually_movingBump_eq_zero (x : ℝ) :
    (fun n : ℕ => movingBump n x) =ᶠ[Filter.atTop] (fun _ : ℕ => (0 : ℝ)) := by
  refine Filter.eventually_atTop.2 ?_
  obtain ⟨N, hN⟩ := exists_nat_gt x
  refine ⟨N, ?_⟩
  intro n hn
  have hle : (N : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hlt : x < (n : ℝ) := lt_of_lt_of_le hN hle
  have hnot : x ∉ Set.Icc (n : ℝ) (n + 1) := by
    intro hx
    exact (not_le_of_gt hlt) hx.1
  simp [movingBump, hnot]

/-- Every translating bump has Lebesgue integral one over the real line. -/
lemma integral_movingBump (n : ℕ) :
    (∫ x : ℝ, movingBump n x) = (1 : ℝ) := by
  calc
    ∫ x : ℝ, movingBump n x
        = ∫ x : ℝ, (Set.Icc (n : ℝ) (n + 1)).indicator (1 : ℝ → ℝ) x := by
            simpa [movingBump_eq_indicator n]
    _ = MeasureTheory.volume.real (Set.Icc (n : ℝ) (n + 1)) := by
            simpa using
              (MeasureTheory.integral_indicator_one (μ := MeasureTheory.volume)
                (s := Set.Icc (n : ℝ) (n + 1)) (hs := measurableSet_Icc))
    _ = (1 : ℝ) := by
            simpa using Real.volume_real_Icc_of_le (show (n : ℝ) ≤ n + 1 by linarith)

/-- The translating bumps converge pointwise to zero and have integrals converging to one, while the integral of their pointwise limit is zero. -/
theorem movingBump_pointwise_integral_counterexample :
    (∀ x : ℝ, Filter.Tendsto (fun n : ℕ => movingBump n x)
      Filter.atTop (𝓝 (0 : ℝ))) ∧
    (∀ n : ℕ, ∫ x, movingBump n x = (1 : ℝ)) ∧
    ((∫ x : ℝ, (0 : ℝ)) = (0 : ℝ)) ∧
    (Filter.Tendsto (fun n : ℕ => ∫ x, movingBump n x) Filter.atTop (𝓝 (1 : ℝ))) ∧
    (1 : ℝ) ≠ (0 : ℝ) := by
  refine And.intro ?h_pointwise ?hrest
  · intro x
    have h_eventual := eventually_movingBump_eq_zero x
    have h_tendsto :
        Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds
    exact (Filter.tendsto_congr' h_eventual).2 h_tendsto
  · refine And.intro ?h_integral ?hrest2
    · intro n
      exact integral_movingBump n
    · refine And.intro ?h_zero ?hrest3
      · simp
      · refine And.intro ?h_tendsto ?h_ne
        · have hconst :
              (fun n : ℕ => ∫ x, movingBump n x) = fun _ : ℕ => (1 : ℝ) := by
            funext n
            exact integral_movingBump n
          have h_tendsto_const :
              Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (𝓝 (1 : ℝ)) :=
            tendsto_const_nhds
          simpa [hconst] using h_tendsto_const
        · norm_num

/-- The series of differences of consecutive half-open unit-interval indicators converges pointwise from index one to the indicator of [1, 2), but integration does not commute with this series. -/
theorem telescoping_indicator_series_counterexample :
    let f : ℕ → ℝ → ℝ := fun n x =>
      Set.indicator (Set.Ico (n : ℝ) ((n : ℝ) + 1)) (fun _ => (1 : ℝ)) x -
        Set.indicator (Set.Ico ((n : ℝ) + 1) ((n : ℝ) + 2)) (fun _ => (1 : ℝ)) x
    let g : ℝ → ℝ := fun x => Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ => (1 : ℝ)) x
    (∀ x : ℝ,
      Filter.Tendsto
        (fun N : ℕ => Finset.sum (Finset.range N) (fun n => f (n + 1) x))
        Filter.atTop
        (nhds (g x))) ∧
      (∫ x, (tsum (fun n : ℕ => f (n + 1) x)) ∂ MeasureTheory.volume) ≠
        tsum (fun n : ℕ => (∫ x, f (n + 1) x ∂ MeasureTheory.volume)) := by
  classical
  let f : ℕ → ℝ → ℝ := fun n x =>
    Set.indicator (Set.Ico (n : ℝ) ((n : ℝ) + 1)) (fun _ => (1 : ℝ)) x -
      Set.indicator (Set.Ico ((n : ℝ) + 1) ((n : ℝ) + 2)) (fun _ => (1 : ℝ)) x
  let g : ℝ → ℝ := fun x => Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ => (1 : ℝ)) x
  change (∀ x : ℝ,
      Filter.Tendsto
        (fun N : ℕ => Finset.sum (Finset.range N) (fun n => f (n + 1) x))
        Filter.atTop
        (nhds (g x))) ∧
      (∫ x, (tsum (fun n : ℕ => f (n + 1) x)) ∂ MeasureTheory.volume) ≠
        tsum (fun n : ℕ => (∫ x, f (n + 1) x ∂ MeasureTheory.volume))
  let tail : ℕ → ℝ → ℝ := fun N x =>
    Set.indicator (Set.Ico ((N : ℝ) + 1) ((N : ℝ) + 2)) (fun _ => (1 : ℝ)) x
  have h_f_succ : ∀ n x, f (n + 1) x = tail n x - tail (n + 1) x := by
    intro n x
    simp [f, tail, add_assoc, add_left_comm, add_comm]
    have htwo : (n : ℝ) + (1 + 1) = (n : ℝ) + 2 := by ring
    rw [htwo]
  have h_partialSum : ∀ x N,
      Finset.sum (Finset.range N) (fun n => f (n + 1) x) = g x - tail N x := by
    intro x N
    induction N with
    | zero =>
        simp [g, tail]
    | succ N hN =>
        rw [Finset.sum_range_succ, hN, h_f_succ]
        ring
  have h_tail_tendsto_zero : ∀ x : ℝ,
      Filter.Tendsto (fun N : ℕ => tail N x) Filter.atTop (nhds 0) := by
    intro x
    rcases exists_nat_gt x with ⟨N0, hN0⟩
    have h_eventually_eq_zero : (fun N : ℕ => tail N x) =ᶠ[Filter.atTop] fun _ => (0 : ℝ) := by
      refine Filter.eventually_atTop.2 ?_
      refine ⟨N0, ?_⟩
      intro N hN
      have hcast : (N0 : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast hN
      have hx_lt : x < (N : ℝ) + 1 := by linarith
      have hnotmem : x ∉ Set.Ico ((N : ℝ) + 1) ((N : ℝ) + 2) := by
        intro hxmem
        exact not_lt_of_ge hxmem.1 hx_lt
      simp [tail, hnotmem]
    exact Filter.Tendsto.congr' h_eventually_eq_zero.symm tendsto_const_nhds
  have h_pointwise_tendsto : ∀ x : ℝ,
      Filter.Tendsto
        (fun N : ℕ => Finset.sum (Finset.range N) (fun n => f (n + 1) x))
        Filter.atTop
        (nhds (g x)) := by
    intro x
    have hsum : (fun N : ℕ => Finset.sum (Finset.range N) (fun n => f (n + 1) x)) =
        (fun N : ℕ => g x - tail N x) := by
      funext N
      exact h_partialSum x N
    rw [hsum]
    have hgconst : Filter.Tendsto (fun _ : ℕ => g x) Filter.atTop (nhds (g x)) := tendsto_const_nhds
    have hsub : Filter.Tendsto (fun N : ℕ => g x - tail N x) Filter.atTop (nhds (g x - 0)) :=
      hgconst.sub (h_tail_tendsto_zero x)
    simpa using hsub
  have h_tsum_eq_g : ∀ x : ℝ, tsum (fun n : ℕ => f (n + 1) x) = g x := by
    intro x
    rcases exists_nat_gt x with ⟨M, hM⟩
    have h_tail_zero_of_ge : ∀ {N : ℕ}, M ≤ N → tail N x = 0 := by
      intro N hMN
      have hcast : (M : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast hMN
      have hx_lt : x < (N : ℝ) + 1 := by linarith
      have hnotmem : x ∉ Set.Ico ((N : ℝ) + 1) ((N : ℝ) + 2) := by
        intro hxmem
        exact not_lt_of_ge hxmem.1 hx_lt
      simp [tail, hnotmem]
    have h_zero_outside : ∀ n ∉ Finset.range M, f (n + 1) x = 0 := by
      intro n hn
      have hMn : M ≤ n := Nat.le_of_not_gt (by simpa [Finset.mem_range] using hn)
      calc
        f (n + 1) x = tail n x - tail (n + 1) x := h_f_succ n x
        _ = 0 := by
          have h1 : tail n x = 0 := h_tail_zero_of_ge hMn
          have h2 : tail (n + 1) x = 0 := h_tail_zero_of_ge (Nat.le_trans hMn (Nat.le_succ n))
          simp [h1, h2]
    calc
      tsum (fun n : ℕ => f (n + 1) x) =
          Finset.sum (Finset.range M) (fun n => f (n + 1) x) := by
            exact tsum_eq_sum h_zero_outside
      _ = g x - tail M x := h_partialSum x M
      _ = g x := by
            have hM0 : tail M x = 0 := h_tail_zero_of_ge le_rfl
            simp [hM0]
  have h_integrable_tail : ∀ n : ℕ,
      MeasureTheory.Integrable (fun x : ℝ => tail n x) MeasureTheory.volume := by
    intro n
    refine (MeasureTheory.integrable_indicator_iff (μ := MeasureTheory.volume)
      (f := fun _ : ℝ => (1 : ℝ))
      (s := Set.Ico ((n : ℝ) + 1) ((n : ℝ) + 2)) measurableSet_Ico).2 ?_
    have hfinite : MeasureTheory.volume (Set.Ico ((n : ℝ) + 1) ((n : ℝ) + 2)) ≠ ⊤ := by
      rw [Real.volume_Ico]
      simp
    exact MeasureTheory.integrableOn_const hfinite
  have h_integral_tail : ∀ n : ℕ,
      (∫ x, tail n x ∂ MeasureTheory.volume) = 1 := by
    intro n
    rw [MeasureTheory.integral_indicator_const (μ := MeasureTheory.volume) (X := ℝ)
      (s := Set.Ico ((n : ℝ) + 1) ((n : ℝ) + 2)) (e := (1 : ℝ)) measurableSet_Ico]
    simp [MeasureTheory.Measure.real, Real.volume_Ico]
    norm_num
  have h_integral_term_zero : ∀ n : ℕ,
      (∫ x, f (n + 1) x ∂ MeasureTheory.volume) = 0 := by
    intro n
    have h_fun : (fun x : ℝ => f (n + 1) x) = fun x : ℝ => tail n x - tail (n + 1) x := by
      funext x
      exact h_f_succ n x
    rw [h_fun]
    rw [MeasureTheory.integral_sub (h_integrable_tail n) (h_integrable_tail (n + 1))]
    rw [h_integral_tail n, h_integral_tail (n + 1)]
    norm_num
  have h_integral_g : (∫ x, g x ∂ MeasureTheory.volume) = 1 := by
    rw [MeasureTheory.integral_indicator_const (μ := MeasureTheory.volume) (X := ℝ)
      (s := Set.Ico (1 : ℝ) 2) (e := (1 : ℝ)) measurableSet_Ico]
    simp [MeasureTheory.Measure.real, Real.volume_Ico]
    norm_num
  have h_left_eq_one :
      (∫ x, (tsum (fun n : ℕ => f (n + 1) x)) ∂ MeasureTheory.volume) = 1 := by
    calc
      (∫ x, (tsum (fun n : ℕ => f (n + 1) x)) ∂ MeasureTheory.volume) =
          (∫ x, g x ∂ MeasureTheory.volume) := by
            refine MeasureTheory.integral_congr_ae ?_
            exact Filter.Eventually.of_forall h_tsum_eq_g
      _ = 1 := h_integral_g
  have h_right_eq_zero :
      tsum (fun n : ℕ => (∫ x, f (n + 1) x ∂ MeasureTheory.volume)) = 0 := by
    have hfun : (fun n : ℕ => (∫ x, f (n + 1) x ∂ MeasureTheory.volume)) =
        (fun _ : ℕ => (0 : ℝ)) := by
      funext n
      exact h_integral_term_zero n
    rw [hfun]
    simp
  constructor
  · exact h_pointwise_tendsto
  · intro hEq
    have hcontr : (1 : ℝ) = 0 := by
      calc
        (1 : ℝ) = (∫ x, (tsum (fun n : ℕ => f (n + 1) x)) ∂ MeasureTheory.volume) :=
          h_left_eq_one.symm
        _ = tsum (fun n : ℕ => (∫ x, f (n + 1) x ∂ MeasureTheory.volume)) := hEq
        _ = 0 := h_right_eq_zero
    norm_num at hcontr

end MeasureTheory
