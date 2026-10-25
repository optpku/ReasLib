import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section02
import ReasLib.Analysis.SpecificLimits.FunctionSequences
import ReasLib.MeasureTheory.Integral.PointwiseConvergence
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f6ab7697be3214514f8b5567



open scoped Topology

section Chap03
section Section02

                                                                  
                                                                    
                                                                         
                                                                   

def recovered_0 {X Y : Type*} [MetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) : Prop :=
  ∀ x : X, Filter.Tendsto (fun n : ℕ => f n x) Filter.atTop (𝓝 (g x))

                                                                  
                               

example : @recovered_0 = (by first | exact @_root_.PointwiseConvergent | (apply _root_.PointwiseConvergent <;> assumption) | (intros; apply _root_.PointwiseConvergent <;> assumption)) := rfl
#print axioms recovered_0
abbrev PointwiseConvergent {X Y : Type*} [MetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) : Prop :=
  ∀ x : X, Filter.Tendsto (fun n : ℕ => f n x) Filter.atTop (𝓝 (g x))

                                                                  
                               

theorem recovered_1 (x : ℝ) :
    Filter.Tendsto (fun n : ℕ => x / (n : ℝ)) Filter.atTop (𝓝 (0 : ℝ)) := by
  first
  | exact _root_.tendsto_const_div_atTop_nhds_zero_nat
  | exact _root_.tendsto_const_div_atTop_nhds_zero_nat (x := x)
  | solve | apply _root_.tendsto_const_div_atTop_nhds_zero_nat <;> assumption
  | solve | symm; apply _root_.tendsto_const_div_atTop_nhds_zero_nat <;> assumption

#print axioms recovered_1
alias «tendsto_const_div_nat_atTop» := recovered_1

lemma recovered_2
    {r : ℝ} (hr : 0 ≤ r) (h : r < 1) : |r| < 1 := by
  first
  | exact _root_.helperForExample_3_2_4_abs_lt_one_of_nonneg_of_lt_one
  | exact _root_.helperForExample_3_2_4_abs_lt_one_of_nonneg_of_lt_one (r := r) (hr := hr) (h := h)
  | solve | apply _root_.helperForExample_3_2_4_abs_lt_one_of_nonneg_of_lt_one <;> assumption
  | solve | symm; apply _root_.helperForExample_3_2_4_abs_lt_one_of_nonneg_of_lt_one <;> assumption

#print axioms recovered_2
alias «helperForExample_3_2_4_abs_lt_one_of_nonneg_of_lt_one» := recovered_2

lemma recovered_3
    {r : ℝ} (hr : r ≤ 1) (h : ¬ r < 1) : r = 1 := by
  first
  | exact _root_.eq_of_le_of_not_lt
  | exact _root_.eq_of_le_of_not_lt (r := r) (hr := hr) (h := h)
  | solve | apply _root_.eq_of_le_of_not_lt <;> assumption
  | solve | symm; apply _root_.eq_of_le_of_not_lt <;> assumption

#print axioms recovered_3
alias «helperForExample_3_2_4_eq_one_of_le_one_of_not_lt_one» := recovered_3

theorem recovered_4 :
    PointwiseConvergent
      (X := {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1})
      (Y := ℝ)
      (fun n x => (x : ℝ) ^ n)
      (fun x => if (x : ℝ) < 1 then 0 else 1) := by
  first
  | exact _root_.Real.tendsto_pow_on_Icc_zero_one
  | solve | apply _root_.Real.tendsto_pow_on_Icc_zero_one <;> assumption
  | solve | symm; apply _root_.Real.tendsto_pow_on_Icc_zero_one <;> assumption

#print axioms recovered_4
alias «pointwiseConvergent_pow_on_unitInterval» := recovered_4

lemma recovered_5 :
    (Filter.NeBot (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ))) := by
  have hIcc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · norm_num
    · norm_num
  have hclosure : closure (Set.Ico (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 := by
    simpa using (closure_Ico (a := (0 : ℝ)) (b := (1 : ℝ)) zero_ne_one)
  have hmem : (1 : ℝ) ∈ closure (Set.Ico (0 : ℝ) 1) := by
    simpa [hclosure] using hIcc
  exact (mem_closure_iff_nhdsWithin_neBot.mp hmem)
#print axioms recovered_5
alias «helperForExample_3_2_5_nhdsWithin_Ico_neBot» := recovered_5

theorem recovered_6 :
    (∀ n : ℕ,
      Filter.Tendsto (fun x : ℝ => x ^ n) (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ))
        (𝓝 (1 : ℝ))) ∧
    (∀ x ∈ Set.Ico (0 : ℝ) 1,
      Filter.Tendsto (fun n : ℕ => x ^ n) Filter.atTop (𝓝 (0 : ℝ))) ∧
    (Filter.Tendsto (fun x : ℝ => (0 : ℝ)) (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ))
        (𝓝 (0 : ℝ))) ∧
    (¬ Filter.Tendsto (fun x : ℝ => (0 : ℝ)) (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ))
        (𝓝 (1 : ℝ))) := by
  first
  | exact _root_.Real.pow_iterated_limits_on_Ico_zero_one
  | solve | apply _root_.Real.pow_iterated_limits_on_Ico_zero_one <;> assumption
  | solve | symm; apply _root_.Real.pow_iterated_limits_on_Ico_zero_one <;> assumption

#print axioms recovered_6
alias «pointwiseConvergence_not_preserve_limit_on_Ico» := recovered_6

noncomputable def recovered_7 (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ)) then
    2 * (n + 1 : ℝ)
  else
    0

                                                                                        

example : @recovered_7 = (by first | exact @_root_.MeasureTheory.spikeFunction | (apply _root_.MeasureTheory.spikeFunction <;> assumption) | (intros; apply _root_.MeasureTheory.spikeFunction <;> assumption)) := rfl
#print axioms recovered_7
noncomputable abbrev spikeFunction (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ)) then
    2 * (n + 1 : ℝ)
  else
    0

                                                                                        

lemma recovered_8 (n : ℕ) :
    spikeFunction n =
      Set.indicator (Set.Icc (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ)))
        (fun _ : ℝ => 2 * (n + 1 : ℝ)) := by
  funext x
  by_cases hx :
      x ∈ Set.Icc (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ))
  · simp [spikeFunction, Set.indicator, hx]
  · simp [spikeFunction, Set.indicator, hx]
#print axioms recovered_8
alias «helperForExample_3_2_6_spikeFunction_as_indicator» := recovered_8

lemma recovered_9 (n : ℕ) :
    (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) ∧
    1 / (2 * (n + 1 : ℝ)) ≤ 1 / (n + 1 : ℝ) ∧
    1 / (n + 1 : ℝ) ≤ (1 : ℝ) := by
  first
  | exact _root_.MeasureTheory.spikeFunction_endpoints
  | exact _root_.MeasureTheory.spikeFunction_endpoints (n := n)
  | solve | apply _root_.MeasureTheory.spikeFunction_endpoints <;> assumption
  | solve | symm; apply _root_.MeasureTheory.spikeFunction_endpoints <;> assumption

#print axioms recovered_9
alias «helperForExample_3_2_6_endpoints_properties» := recovered_9

lemma recovered_10 (x : ℝ) :
    (∀ᶠ n in Filter.atTop, spikeFunction n x = 0) := by
  by_cases hx : x ≤ 0
  · refine Filter.eventually_atTop.2 ?_
    refine ⟨0, ?_⟩
    intro n hn
    have hpos : (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) :=
      (helperForExample_3_2_6_endpoints_properties n).1
    have hxlt : x < 1 / (2 * (n + 1 : ℝ)) :=
      lt_of_le_of_lt hx hpos
    have hnot :
        x ∉ Set.Icc (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ)) := by
      intro hxmem
      exact (not_lt_of_ge hxmem.1) hxlt
    unfold spikeFunction
    exact if_neg hnot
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
    exact if_neg hnot
#print axioms recovered_10
alias «helperForExample_3_2_6_eventually_spikeFunction_eq_zero» := recovered_10

lemma recovered_11 (n : ℕ) :
    IntervalIntegrable (spikeFunction n) (μ := MeasureTheory.volume) (0 : ℝ) 1 := by
  have h_eq := helperForExample_3_2_6_spikeFunction_as_indicator n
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
#print axioms recovered_11
alias «helperForExample_3_2_6_intervalIntegrable_spikeFunction» := recovered_11

lemma recovered_12 (n : ℕ) :
    ∫ x in (0 : ℝ)..(1 : ℝ), spikeFunction n x = (1 : ℝ) := by
  let l : ℝ := 1 / (2 * (n + 1 : ℝ))
  let u : ℝ := 1 / (n + 1 : ℝ)
  have h_eq :
      spikeFunction n =
        Set.indicator (Set.Icc l u) (fun _ : ℝ => 2 * (n + 1 : ℝ)) := by
    simpa [l, u] using helperForExample_3_2_6_spikeFunction_as_indicator n
  have hprops := helperForExample_3_2_6_endpoints_properties n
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
#print axioms recovered_12
alias «helperForExample_3_2_6_intervalIntegral_spikeFunction» := recovered_12

theorem recovered_13 :
    PointwiseConvergent spikeFunction (fun _ : ℝ => 0) ∧
    (∀ n : ℕ,
      IntervalIntegrable (spikeFunction n) (μ := MeasureTheory.volume) (0 : ℝ) 1) ∧
    (∀ n : ℕ, ∫ x in (0 : ℝ)..(1 : ℝ), spikeFunction n x = (1 : ℝ)) ∧
    (∫ x in (0 : ℝ)..(1 : ℝ), (0 : ℝ)) = (0 : ℝ) ∧
    (Filter.Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..(1 : ℝ), spikeFunction n x)
        Filter.atTop (𝓝 (1 : ℝ))) ∧
    (1 : ℝ) ≠ (0 : ℝ) := by
  refine And.intro ?h_pointwise ?hrest
  · dsimp [PointwiseConvergent]
    intro x
    have h_eventual := helperForExample_3_2_6_eventually_spikeFunction_eq_zero x
    have h_tendsto :
        Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds
    have h_eq :
        (fun n : ℕ => spikeFunction n x) =ᶠ[Filter.atTop] (fun _ : ℕ => (0 : ℝ)) :=
      h_eventual
    exact (Filter.tendsto_congr' h_eq).2 h_tendsto
  · refine And.intro ?h_integrable ?hrest2
    · intro n
      exact helperForExample_3_2_6_intervalIntegrable_spikeFunction n
    · refine And.intro ?h_integral ?hrest3
      · intro n
        exact helperForExample_3_2_6_intervalIntegral_spikeFunction n
      · refine And.intro ?h_zero ?hrest4
        · simp
        · refine And.intro ?h_tendsto ?h_ne
          · have hconst :
                (fun n : ℕ =>
                  ∫ x in (0 : ℝ)..(1 : ℝ), spikeFunction n x) =
                fun _ : ℕ => (1 : ℝ) := by
              funext n
              exact helperForExample_3_2_6_intervalIntegral_spikeFunction n
            have h_tendsto_const :
                Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (𝓝 (1 : ℝ)) :=
              tendsto_const_nhds
            simpa [hconst] using h_tendsto_const
          · norm_num
#print axioms recovered_13
alias «counterexample_pointwiseIntegral_limit» := recovered_13

noncomputable def recovered_14 (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (n : ℝ) (n + 1) then 1 else 0

                                                                             

example : @recovered_14 = (by first | exact @_root_.MeasureTheory.movingBump | (apply _root_.MeasureTheory.movingBump <;> assumption) | (intros; apply _root_.MeasureTheory.movingBump <;> assumption)) := rfl
#print axioms recovered_14
noncomputable abbrev movingBump (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (n : ℝ) (n + 1) then 1 else 0

                                                                             

lemma recovered_15 (n : ℕ) :
    movingBump n = (Set.Icc (n : ℝ) (n + 1)).indicator (1 : ℝ → ℝ) := by
  funext x
  by_cases hx : x ∈ Set.Icc (n : ℝ) (n + 1)
  · simp [movingBump, hx]
  · simp [movingBump, hx]
#print axioms recovered_15
alias «helperForExample_3_2_7_movingBump_eq_indicator» := recovered_15

lemma recovered_16 (x : ℝ) :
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
#print axioms recovered_16
alias «helperForExample_3_2_7_eventually_movingBump_eq_zero» := recovered_16

lemma recovered_17 (n : ℕ) :
    MeasureTheory.volume.real (Set.Icc (n : ℝ) (n + 1)) = (1 : ℝ) := by
  first
  | exact _root_.helperForExample_3_2_7_volume_real_Icc_nat
  | exact _root_.helperForExample_3_2_7_volume_real_Icc_nat (n := n)
  | solve | apply _root_.helperForExample_3_2_7_volume_real_Icc_nat <;> assumption
  | solve | symm; apply _root_.helperForExample_3_2_7_volume_real_Icc_nat <;> assumption

#print axioms recovered_17
alias «helperForExample_3_2_7_volume_real_Icc_nat» := recovered_17

lemma recovered_18 (n : ℕ) :
    (∫ x : ℝ, movingBump n x) = (1 : ℝ) := by
  calc
    ∫ x : ℝ, movingBump n x
        = ∫ x : ℝ, (Set.Icc (n : ℝ) (n + 1)).indicator (1 : ℝ → ℝ) x := by
            simpa [helperForExample_3_2_7_movingBump_eq_indicator n]
    _ = MeasureTheory.volume.real (Set.Icc (n : ℝ) (n + 1)) := by
            simpa using
              (MeasureTheory.integral_indicator_one (μ := MeasureTheory.volume)
                (s := Set.Icc (n : ℝ) (n + 1)) (hs := measurableSet_Icc))
    _ = (1 : ℝ) := by
            simpa using (helperForExample_3_2_7_volume_real_Icc_nat n)
#print axioms recovered_18
alias «helperForExample_3_2_7_integral_movingBump» := recovered_18

theorem recovered_19 :
    PointwiseConvergent movingBump (fun _ : ℝ => 0) ∧
    (∀ n : ℕ, ∫ x, movingBump n x = (1 : ℝ)) ∧
    ((∫ x : ℝ, (0 : ℝ)) = (0 : ℝ)) ∧
    (Filter.Tendsto (fun n : ℕ => ∫ x, movingBump n x) Filter.atTop (𝓝 (1 : ℝ))) ∧
    (1 : ℝ) ≠ (0 : ℝ) := by
  refine And.intro ?h_pointwise ?hrest
  · dsimp [PointwiseConvergent]
    intro x
    have h_eventual := helperForExample_3_2_7_eventually_movingBump_eq_zero x
    have h_tendsto :
        Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds
    exact (Filter.tendsto_congr' h_eventual).2 h_tendsto
  · refine And.intro ?h_integral ?hrest2
    · intro n
      exact helperForExample_3_2_7_integral_movingBump n
    · refine And.intro ?h_zero ?hrest3
      · simp
      · refine And.intro ?h_tendsto ?h_ne
        · have hconst :
              (fun n : ℕ => ∫ x, movingBump n x) = fun _ : ℕ => (1 : ℝ) := by
            funext n
            exact helperForExample_3_2_7_integral_movingBump n
          have h_tendsto_const :
              Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (𝓝 (1 : ℝ)) :=
            tendsto_const_nhds
          simpa [hconst] using h_tendsto_const
        · norm_num
#print axioms recovered_19
alias «movingBump_pointwiseIntegral_counterexample» := recovered_19

theorem recovered_20 :
    PointwiseConvergent
      (X := {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1})
      (Y := ℝ)
      (fun n x => (x : ℝ) ^ n)
      (fun x => if (x : ℝ) < 1 then 0 else 1) := by
  first
  | exact _root_.Real.tendsto_pow_on_Icc_zero_one
  | solve | apply _root_.Real.tendsto_pow_on_Icc_zero_one <;> assumption
  | solve | symm; apply _root_.Real.tendsto_pow_on_Icc_zero_one <;> assumption

#print axioms recovered_20
alias «pointwiseConvergent_pow_on_Icc_zero_one» := recovered_20

lemma recovered_21 :
    (if (2 : ℝ) < 1 then (0 : ℝ) else 1) = 1 := by
  first
  | exact _root_.helperForExample_3_2_9_limitValue_at_two
  | solve | apply _root_.helperForExample_3_2_9_limitValue_at_two <;> assumption
  | solve | symm; apply _root_.helperForExample_3_2_9_limitValue_at_two <;> assumption

#print axioms recovered_21
alias «helperForExample_3_2_9_limitValue_at_two» := recovered_21

lemma recovered_22 :
    ¬ Filter.Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)) Filter.atTop (𝓝 (1 : ℝ)) := by
  first
  | exact _root_.helperForExample_3_2_9_not_tendsto_pow_two_nhds_one
  | solve | apply _root_.helperForExample_3_2_9_not_tendsto_pow_two_nhds_one <;> assumption
  | solve | symm; apply _root_.helperForExample_3_2_9_not_tendsto_pow_two_nhds_one <;> assumption

#print axioms recovered_22
alias «helperForExample_3_2_9_not_tendsto_pow_two_nhds_one» := recovered_22

theorem recovered_23 :
    ¬ TendstoUniformly
        (fun n x => (x : ℝ) ^ n)
        (fun x => if (x : ℝ) < 1 then 0 else 1)
        Filter.atTop := by
  first
  | exact _root_.not_tendstoUniformly_pow_on_Icc_zero_one
  | solve | apply _root_.not_tendstoUniformly_pow_on_Icc_zero_one <;> assumption
  | solve | symm; apply _root_.not_tendstoUniformly_pow_on_Icc_zero_one <;> assumption

#print axioms recovered_23
alias «not_tendstoUniformly_pow_on_Icc_zero_one» := recovered_23

def recovered_24 {X Y : Type*} [MetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) : Prop :=
  TendstoUniformly f g Filter.atTop

                                                                                 
                                             

example : @recovered_24 = (by first | exact @_root_.UniformlyConvergent | (apply _root_.UniformlyConvergent <;> assumption) | (intros; apply _root_.UniformlyConvergent <;> assumption)) := rfl
#print axioms recovered_24
abbrev UniformlyConvergent {X Y : Type*} [MetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) : Prop :=
  TendstoUniformly f g Filter.atTop

                                                                                 
                                             

theorem recovered_25
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) :
    UniformlyConvergent f g → PointwiseConvergent f g := by
  first
  | exact _root_.uniformlyConvergent_implies_pointwiseConvergent
  | exact _root_.uniformlyConvergent_implies_pointwiseConvergent (X := X) (Y := Y) (f := f) (g := g)
  | solve | apply _root_.uniformlyConvergent_implies_pointwiseConvergent <;> assumption
  | solve | symm; apply _root_.uniformlyConvergent_implies_pointwiseConvergent <;> assumption

#print axioms recovered_25
alias «uniformlyConvergent_implies_pointwiseConvergent» := recovered_25

lemma recovered_26
    (x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) : |(x : ℝ)| ≤ 1 := by
  first
  | exact _root_.helperForExample_3_2_11_abs_val_le_one
  | exact _root_.helperForExample_3_2_11_abs_val_le_one (x := x)
  | solve | apply _root_.helperForExample_3_2_11_abs_val_le_one <;> assumption
  | solve | symm; apply _root_.helperForExample_3_2_11_abs_val_le_one <;> assumption

#print axioms recovered_26
alias «helperForExample_3_2_11_abs_val_le_one» := recovered_26

lemma recovered_27
    (x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) (n : ℕ) :
    dist (0 : ℝ) ((x : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
  first
  | exact _root_.Real.dist_zero_div_nat_le_one_div_nat
  | exact _root_.Real.dist_zero_div_nat_le_one_div_nat (x := x) (n := n)
  | solve | apply _root_.Real.dist_zero_div_nat_le_one_div_nat <;> assumption
  | solve | symm; apply _root_.Real.dist_zero_div_nat_le_one_div_nat <;> assumption

#print axioms recovered_27
alias «helperForExample_3_2_11_dist_zero_div_nat_le_one_div_nat» := recovered_27

theorem recovered_28 :
    UniformlyConvergent
      (X := {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1})
      (Y := ℝ)
      (fun n x => (x : ℝ) / (n : ℝ))
      (fun _ => (0 : ℝ)) := by
  first
  | exact _root_.Real.tendstoUniformly_div_nat_on_Icc_zero_one
  | solve | apply _root_.Real.tendstoUniformly_div_nat_on_Icc_zero_one <;> assumption
  | solve | symm; apply _root_.Real.tendstoUniformly_div_nat_on_Icc_zero_one <;> assumption

#print axioms recovered_28
alias «uniformlyConvergent_x_div_nat_on_Icc_zero_one» := recovered_28

theorem recovered_29
    {X Y : Type*} [MetricSpace Y] (E : Set X)
    (f : ℕ → X → Y) (g : X → Y) :
    (PointwiseConvergent f g →
        PointwiseConvergent (X := {x : X // x ∈ E}) (Y := Y)
          (fun n x => f n x) (fun x => g x)) ∧
      (UniformlyConvergent f g →
        UniformlyConvergent (X := {x : X // x ∈ E}) (Y := Y)
          (fun n x => f n x) (fun x => g x)) := by
  first
  | exact _root_.convergence_restrict_subset
  | exact _root_.convergence_restrict_subset (X := X) (Y := Y) (E := E) (f := f) (g := g)
  | solve | apply _root_.convergence_restrict_subset <;> assumption
  | solve | symm; apply _root_.convergence_restrict_subset <;> assumption

#print axioms recovered_29
alias «convergence_restrict_subset» := recovered_29
end Section02
end Chap03



end Recovery_F_f6ab7697be3214514f8b5567
