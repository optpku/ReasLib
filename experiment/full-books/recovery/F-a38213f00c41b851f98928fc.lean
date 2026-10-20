import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section05
import ReasLib.Algebra.BigOperators.FiniteSum
import ReasLib.Analysis.Normed.BoundedFunction
import ReasLib.Analysis.Normed.FunctionSeries
import ReasLib.Analysis.SpecificLimits.GeometricSeries
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a38213f00c41b851f98928fc

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



section Chap03
section Section05

                                                                                 
                                                                                   
                                                                             

def recovered_0 {X : Type*} {N : ℕ} (f : Fin N → X → Real) : X → Real :=
  fun x => Finset.univ.sum (fun i => f i x)

                                                                              

theorem recovered_owner_equation_0 {X : Type*} {N : ℕ} (f : Fin N → X → Real) : recovered_0 (X := X) (N := N) (f := f) = (_root_.finite_sum_objective f) := by rfl
#print axioms recovered_owner_equation_0
#print axioms recovered_0
abbrev finiteSumRealFunctions {X : Type*} {N : ℕ} (f : Fin N → X → Real) : X → Real :=
  fun x => Finset.univ.sum (fun i => f i x)

                                                                              

def recovered_1 : Fin 3 → ℝ → ℝ :=
  ![(fun x : ℝ => x), (fun x : ℝ => x ^ 2), (fun x : ℝ => x ^ 3)]

                                                                                    
                                                                   

example : @recovered_1 = (by first | exact @_root_.example351_fi | (apply _root_.example351_fi <;> assumption) | (intros; apply _root_.example351_fi <;> assumption)) := rfl
#print axioms recovered_1
abbrev example351_fi : Fin 3 → ℝ → ℝ :=
  ![(fun x : ℝ => x), (fun x : ℝ => x ^ 2), (fun x : ℝ => x ^ 3)]

                                                                                    
                                                                   

def recovered_2 : ℝ → ℝ :=
  finiteSumRealFunctions example351_fi

                                                                      

example : @recovered_2 = (by first | exact @_root_.example351_f | (apply _root_.example351_f <;> assumption) | (intros; apply _root_.example351_f <;> assumption)) := rfl
#print axioms recovered_2
abbrev example351_f : ℝ → ℝ :=
  finiteSumRealFunctions example351_fi

                                                                      

lemma recovered_3 (x : ℝ) :
    example351_f x = x + x ^ 2 + x ^ 3 := by
  first
  | exact _root_.example351_f_apply
  | exact _root_.example351_f_apply (x := x)
  | solve | apply _root_.example351_f_apply <;> assumption
  | solve | symm; apply _root_.example351_f_apply <;> assumption

#print axioms recovered_3
alias «example351_f_apply» := recovered_3

lemma recovered_4
    {X Y : Type*} [Nonempty X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (f : Fin n → X → Y)
    (hfb : ∀ i, ∃ y0 : Y, ∃ M : ℝ, ∀ x : X, dist (f i x) y0 ≤ M) :
    ∃ c : Fin n → Y, ∃ B : Fin n → ℝ, ∀ i x, dist (f i x) (c i) ≤ B i := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Normed.BoundedFunction.0.ReasLib.chooseCentersAndBounds")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Normed.BoundedFunction.0.ReasLib.chooseCentersAndBounds") (X := X) (Y := Y) (n := n) (f := f) (hfb := hfb)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Normed.BoundedFunction.0.ReasLib.chooseCentersAndBounds") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Normed.BoundedFunction.0.ReasLib.chooseCentersAndBounds") <;> assumption

#print axioms recovered_4
alias «helperForText_3_5_2_chooseData» := recovered_4

lemma recovered_5
    {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {f : Fin n → X → Y} {c : Fin n → Y} {B : Fin n → ℝ}
    {i : Fin n} {x : X} (h : dist (f i x) (c i) ≤ B i) :
    dist (f i x) (c i) ≤ max (B i) 0 := by
  exact le_trans h (le_max_left _ _)
#print axioms recovered_5
alias «helperForText_3_5_2_dist_le_maxBound» := recovered_5

lemma recovered_6
    {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (f : Fin n → X → Y) (c : Fin n → Y) (x : X) :
    dist (Finset.univ.sum (fun i => f i x))
      (Finset.univ.sum (fun i => c i))
      ≤ Finset.univ.sum (fun i => dist (f i x) (c i)) :=  by
  simpa using
    (dist_sum_sum_le (s := Finset.univ) (f := fun i => f i x) (a := fun i => c i))

/-  Helper for Text 3.5.2: sum of pointwise dists is bounded by sum of max bounds. -/

#print axioms recovered_6
alias «helperForText_3_5_2_dist_sum_sum_le» := recovered_6

lemma recovered_7
    {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (f : Fin n → X → Y) (c : Fin n → Y) (B : Fin n → ℝ)
    (hcB : ∀ i x, dist (f i x) (c i) ≤ B i) (x : X) :
    Finset.univ.sum (fun i => dist (f i x) (c i))
      ≤ Finset.univ.sum (fun i => max (B i) 0) := by
  refine Finset.sum_le_sum ?_
  intro i hi
  exact helperForText_3_5_2_dist_le_maxBound (hcB i x)
#print axioms recovered_7
alias «helperForText_3_5_2_sum_dist_le_sum_max» := recovered_7

theorem recovered_8
    {X Y : Type*} [Nonempty X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (f : Fin n → X → Y)
    (hfb : ∀ i, ∃ y0 : Y, ∃ M : ℝ, ∀ x : X, dist (f i x) y0 ≤ M) :
    ∃ y0 : Y, ∃ M : ℝ, ∀ x : X,
      dist (Finset.univ.sum (fun i => f i x)) y0 ≤ M := by
  first
  | exact _root_.ReasLib.finiteSum_boundedFunctions
  | exact _root_.ReasLib.finiteSum_boundedFunctions (X := X) (Y := Y) (n := n) (f := f) (hfb := hfb)
  | solve | apply _root_.ReasLib.finiteSum_boundedFunctions <;> assumption
  | solve | symm; apply _root_.ReasLib.finiteSum_boundedFunctions <;> assumption

#print axioms recovered_8
alias «finiteSum_boundedFunctions» := recovered_8

theorem recovered_9
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (f : Fin n → X → Y) (hfc : ∀ i, Continuous (f i)) :
    Continuous (fun x => Finset.univ.sum (fun i => f i x)) := by
  refine continuous_finset_sum (s := Finset.univ) ?_
  intro i hi
  exact hfc i
#print axioms recovered_9
alias «finiteSum_continuousFunctions» := recovered_9

open _root_.ReasLib

def recovered_11 {X : Type*} (f : ℕ → X → ℝ) (N : ℕ) : X → ℝ :=
  fun x => (Finset.Icc 1 N).sum (fun n => f n x)

                                                                                          
                                                                   
                                                                                    
                                                                                  
                                                                                     
                                             

example : @recovered_11 = (by first | exact @_root_.ReasLib.seriesPartialSum | (apply _root_.ReasLib.seriesPartialSum <;> assumption) | (intros; apply _root_.ReasLib.seriesPartialSum <;> assumption)) := rfl
#print axioms recovered_11
abbrev seriesPartialSum {X : Type*} (f : ℕ → X → ℝ) (N : ℕ) : X → ℝ :=
  fun x => (Finset.Icc 1 N).sum (fun n => f n x)

                                                                                          
                                                                   
                                                                                    
                                                                                  
                                                                                     
                                             

def recovered_12 {X : Type*} [MetricSpace X]
    (f : ℕ → X → ℝ) (g : X → ℝ) (mode : SeriesConvergenceMode) : Prop :=
  match mode with
  | SeriesConvergenceMode.pointwise =>
      ∀ x, Filter.Tendsto (fun N => seriesPartialSum f N x) Filter.atTop (nhds (g x))
  | SeriesConvergenceMode.uniform =>
      TendstoUniformly (fun N => seriesPartialSum f N) g Filter.atTop

                                                                                                     

example : @recovered_12 = (by first | exact @_root_.ReasLib.seriesConverges | (apply _root_.ReasLib.seriesConverges <;> assumption) | (intros; apply _root_.ReasLib.seriesConverges <;> assumption)) := rfl
#print axioms recovered_12
abbrev seriesConverges {X : Type*} [MetricSpace X]
    (f : ℕ → X → ℝ) (g : X → ℝ) (mode : SeriesConvergenceMode) : Prop :=
  match mode with
  | SeriesConvergenceMode.pointwise =>
      ∀ x, Filter.Tendsto (fun N => seriesPartialSum f N x) Filter.atTop (nhds (g x))
  | SeriesConvergenceMode.uniform =>
      TendstoUniformly (fun N => seriesPartialSum f N) g Filter.atTop

                                                                                                     

def recovered_13 {X : Type*} (f : X → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, |f x| ≤ M

                                                                                
                                                                              
                   

example : @recovered_13 = (by first | exact @_root_.ReasLib.IsBoundedRealFunction | (apply _root_.ReasLib.IsBoundedRealFunction <;> assumption) | (intros; apply _root_.ReasLib.IsBoundedRealFunction <;> assumption)) := rfl
#print axioms recovered_13
abbrev IsBoundedRealFunction {X : Type*} (f : X → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, |f x| ≤ M

                                                                                
                                                                              
                   

noncomputable def recovered_14 {X : Type*} (f : {f : X → ℝ // IsBoundedRealFunction f}) : ℝ :=
  sSup (Set.range fun x => |f.1 x|)

                                                                     

example : @recovered_14 = (by first | exact @_root_.ReasLib.supNorm | (apply _root_.ReasLib.supNorm <;> assumption) | (intros; apply _root_.ReasLib.supNorm <;> assumption)) := rfl
#print axioms recovered_14
noncomputable abbrev supNorm {X : Type*} (f : {f : X → ℝ // IsBoundedRealFunction f}) : ℝ :=
  sSup (Set.range fun x => |f.1 x|)

                                                                     

lemma recovered_15 {X : Type*}
    (f : {f : X → ℝ // IsBoundedRealFunction f}) :
    BddAbove (Set.range (fun x : X => |f.1 x|)) := by
  rcases f.2 with ⟨M, _, hM⟩
  refine ⟨M, ?_⟩
  intro y hy
  rcases hy with ⟨x, rfl⟩
  exact hM x
#print axioms recovered_15
alias «helperForText_3_5_4_bddAbove_range_abs» := recovered_15

lemma recovered_16 {X : Type*}
    (f : {f : X → ℝ // IsBoundedRealFunction f}) (x : X) :
    |f.1 x| ≤ supNorm f := by
  have hbdd : BddAbove (Set.range (fun x : X => |f.1 x|)) :=
    helperForText_3_5_4_bddAbove_range_abs f
  have hx : |f.1 x| ∈ Set.range (fun x : X => |f.1 x|) := by
    exact ⟨x, rfl⟩
  have hle : |f.1 x| ≤ sSup (Set.range (fun x : X => |f.1 x|)) :=
    le_csSup hbdd hx
  simpa [supNorm] using hle
#print axioms recovered_16
alias «helperForText_3_5_4_abs_le_supNorm» := recovered_16

theorem recovered_17 {X : Type*} [Nonempty X]
    (f : {f : X → ℝ // IsBoundedRealFunction f}) :
    0 ≤ supNorm f := by
  classical
  let x0 : X := Classical.choice (inferInstance : Nonempty X)
  have h0 : 0 ≤ |f.1 x0| := abs_nonneg (f.1 x0)
  have hle : |f.1 x0| ≤ supNorm f := helperForText_3_5_4_abs_le_supNorm f x0
  exact le_trans h0 hle
#print axioms recovered_17
alias «supNorm_nonneg» := recovered_17

lemma recovered_18
    {X : Type*} (f : ℕ → X → ℝ) (N : ℕ) (x : X) :
    seriesPartialSum f N x = (Finset.range N).sum (fun n => f (n + 1) x) := by
  classical
  have hIcc : (Finset.Icc 1 N) = Finset.Ico 1 (N + 1) := by
    simpa using (Finset.Ico_succ_right_eq_Icc (a := 1) (b := N)).symm
  simp [seriesPartialSum, hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_comm]
#print axioms recovered_18
alias «helperForTheorem_3_5_seriesPartialSum_eq_sum_range_succ» := recovered_18

lemma recovered_19
    {X : Type*} {f0 : X → ℝ} (hbf : IsBoundedRealFunction f0) (x : X) :
    ‖f0 x‖ ≤ supNorm ⟨f0, hbf⟩ := by
  have h := helperForText_3_5_4_abs_le_supNorm (f := ⟨f0, hbf⟩) x
  simpa [Real.norm_eq_abs] using h
#print axioms recovered_19
alias «helperForTheorem_3_5_norm_le_supNorm» := recovered_19

lemma recovered_20
    {X : Type*} [MetricSpace X] (f : ℕ → X → ℝ)
    (hbounded : ∀ n, IsBoundedRealFunction (f n))
    (hsum : Summable (fun n => supNorm ⟨f n, hbounded n⟩)) :
    TendstoUniformly (fun N => seriesPartialSum f N)
      (fun x => ∑' n, f (n + 1) x) Filter.atTop := by
  have hsum' : Summable (fun n => supNorm ⟨f (n + 1), hbounded (n + 1)⟩) := by
    simpa [Function.comp] using (Summable.comp_injective hsum Nat.succ_injective)
  have hbound :
      ∀ n x, ‖f (n + 1) x‖ ≤ supNorm ⟨f (n + 1), hbounded (n + 1)⟩ := by
    intro n x
    exact helperForTheorem_3_5_norm_le_supNorm (hbounded (n + 1)) x
  have hunif :
      TendstoUniformly (fun N x => ∑ n ∈ Finset.range N, f (n + 1) x)
        (fun x => ∑' n, f (n + 1) x) Filter.atTop :=
    tendstoUniformly_tsum_nat hsum' hbound
  have hcongr :
      (fun N => seriesPartialSum f N) =ᶠ[Filter.atTop]
        (fun N x => ∑ n ∈ Finset.range N, f (n + 1) x) := by
    refine Filter.Eventually.of_forall ?_
    intro N
    funext x
    exact helperForTheorem_3_5_seriesPartialSum_eq_sum_range_succ f N x
  exact (tendstoUniformly_congr hcongr).2 hunif
#print axioms recovered_20
alias «helperForTheorem_3_5_tendstoUniformly_seriesPartialSum_tsum» := recovered_20

lemma recovered_21
    {X : Type*} [MetricSpace X] (f : ℕ → X → ℝ)
    (hcont : ∀ n, Continuous (f n)) :
    ∀ N, Continuous (seriesPartialSum f N) := by
  intro N
  unfold seriesPartialSum
  refine (continuous_finset_sum (s := Finset.Icc 1 N) ?_)
  intro n hn
  exact hcont n
#print axioms recovered_21
alias «helperForTheorem_3_5_seriesPartialSum_continuous» := recovered_21

theorem recovered_22 {X : Type*} [MetricSpace X] (f : ℕ → X → ℝ)
    (hcont : ∀ n, Continuous (f n))
    (hbounded : ∀ n, IsBoundedRealFunction (f n))
    (hsum : Summable (fun n => supNorm ⟨f n, hbounded n⟩)) :
    ∃ g : X → ℝ,
      seriesConverges f g SeriesConvergenceMode.uniform ∧
      Continuous g := by
  let g : X → ℝ := fun x => ∑' n, f (n + 1) x
  have hunif :
      TendstoUniformly (fun N => seriesPartialSum f N) g Filter.atTop :=
    helperForTheorem_3_5_tendstoUniformly_seriesPartialSum_tsum f hbounded hsum
  have hpartial : ∀ N, Continuous (seriesPartialSum f N) :=
    helperForTheorem_3_5_seriesPartialSum_continuous f hcont
  have hcontg : Continuous g := by
    have h_eventually :
        ∃ᶠ N in Filter.atTop, Continuous (seriesPartialSum f N) :=
      Filter.Frequently.of_forall hpartial
    exact TendstoUniformly.continuous hunif h_eventually
  refine ⟨g, ?_, hcontg⟩
  simpa [seriesConverges] using hunif
#print axioms recovered_22
alias «weierstrass_M_test» := recovered_22

def recovered_23 (n : ℕ) (x : {x : ℝ // x ∈ Set.Ioo (-1) 1}) : ℝ :=
  (x : ℝ) ^ n

                                                                            

example : @recovered_23 = (by first | exact @_root_.ReasLib.geometricSeriesTermOnIoo | (apply _root_.ReasLib.geometricSeriesTermOnIoo <;> assumption) | (intros; apply _root_.ReasLib.geometricSeriesTermOnIoo <;> assumption)) := rfl
#print axioms recovered_23
abbrev geometricSeriesTermOnIoo (n : ℕ) (x : {x : ℝ // x ∈ Set.Ioo (-1) 1}) : ℝ :=
  (x : ℝ) ^ n

                                                                            

noncomputable def recovered_24 (x : {x : ℝ // x ∈ Set.Ioo (-1) 1}) : ℝ :=
  (x : ℝ) / (1 - (x : ℝ))

                                                                                              

example : @recovered_24 = (by first | exact @_root_.ReasLib.geometricSeriesSumOnIoo | (apply _root_.ReasLib.geometricSeriesSumOnIoo <;> assumption) | (intros; apply _root_.ReasLib.geometricSeriesSumOnIoo <;> assumption)) := rfl
#print axioms recovered_24
noncomputable abbrev geometricSeriesSumOnIoo (x : {x : ℝ // x ∈ Set.Ioo (-1) 1}) : ℝ :=
  (x : ℝ) / (1 - (x : ℝ))

                                                                                              

lemma recovered_25
    (x : {x : ℝ // x ∈ Set.Ioo (-1) 1}) (N : ℕ) :
    seriesPartialSum geometricSeriesTermOnIoo N x =
      ((x : ℝ) - (x : ℝ) ^ (N + 1)) / (1 - (x : ℝ)) := by
  have hxne : (x : ℝ) ≠ 1 := ne_of_lt x.2.2
  have hmn : (1 : ℕ) ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
  have hIcc : (Finset.Icc 1 N) = Finset.Ico 1 (N + 1) := by
    ext n
    simp [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
  simp [seriesPartialSum, geometricSeriesTermOnIoo, hIcc, geom_sum_Ico' hxne hmn, pow_one]
#print axioms recovered_25
alias «helperForExample_3_5_2_seriesPartialSum_closedForm» := recovered_25

lemma recovered_26
    (x : {x : ℝ // x ∈ Set.Ioo (-1) 1}) (N : ℕ) :
    dist (seriesPartialSum geometricSeriesTermOnIoo N x) (geometricSeriesSumOnIoo x) =
      |(x : ℝ) ^ (N + 1) / (1 - (x : ℝ))| := by
  have hsum := helperForExample_3_5_2_seriesPartialSum_closedForm x N
  have hcalc : ((x : ℝ) - (x : ℝ) ^ (N + 1)) - (x : ℝ) = - (x : ℝ) ^ (N + 1) := by
    ring
  simp [Real.dist_eq, hsum, geometricSeriesSumOnIoo, div_sub_div_same, hcalc, neg_div, abs_neg]
#print axioms recovered_26
alias «helperForExample_3_5_2_dist_to_limit_closedForm» := recovered_26

lemma recovered_27 :
    seriesConverges geometricSeriesTermOnIoo geometricSeriesSumOnIoo
      SeriesConvergenceMode.pointwise := by
  intro x
  have hxabs : |(x : ℝ)| < 1 := (abs_lt).2 x.2
  have hpow0 :
      Filter.Tendsto (fun n : ℕ => (x : ℝ) ^ n) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hxabs
  have hpow :
      Filter.Tendsto (fun n : ℕ => (x : ℝ) ^ (n + 1)) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using hpow0.comp (Filter.tendsto_add_atTop_nat 1)
  have hnum :
      Filter.Tendsto (fun n : ℕ => (x : ℝ) - (x : ℝ) ^ (n + 1)) Filter.atTop
        (nhds (x : ℝ)) := by
    simpa using (tendsto_const_nhds.sub hpow)
  have hdiv :
      Filter.Tendsto
        (fun n : ℕ => ((x : ℝ) - (x : ℝ) ^ (n + 1)) / (1 - (x : ℝ))) Filter.atTop
        (nhds ((x : ℝ) / (1 - (x : ℝ)))) :=
    hnum.div_const (1 - (x : ℝ))
  simpa [geometricSeriesSumOnIoo, helperForExample_3_5_2_seriesPartialSum_closedForm] using hdiv
#print axioms recovered_27
alias «helperForExample_3_5_2_pointwiseConvergence» := recovered_27

noncomputable def recovered_28 (N : ℕ) : ℝ :=
  1 - 1 / (2 : ℝ) ^ (N + 1)

                                                                   

example : @recovered_28 = (by first | exact @(recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.geometricSeries_xNValue") | (apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.geometricSeries_xNValue") <;> assumption) | (intros; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.geometricSeries_xNValue") <;> assumption)) := rfl
#print axioms recovered_28
noncomputable abbrev helperForExample_3_5_2_xNValue (N : ℕ) : ℝ :=
  1 - 1 / (2 : ℝ) ^ (N + 1)

                                                                   

lemma recovered_29 (N : ℕ) :
    (1 / 2 : ℝ) ≤ helperForExample_3_5_2_xNValue N := by
  have htwo : (1 : ℝ) ≤ (2 : ℝ) := by norm_num
  have hpow_le :
      (1 : ℝ) / (2 : ℝ) ^ (N + 1) ≤ (1 : ℝ) / (2 : ℝ) ^ 1 := by
    exact one_div_pow_le_one_div_pow_of_le (a := (2 : ℝ)) htwo
      (Nat.succ_le_succ (Nat.zero_le N))
  have hpow_le' : (1 : ℝ) / (2 : ℝ) ^ (N + 1) ≤ (1 : ℝ) / (2 : ℝ) := by
    simpa using hpow_le
  dsimp [helperForExample_3_5_2_xNValue]
  linarith
#print axioms recovered_29
alias «helperForExample_3_5_2_xN_ge_half» := recovered_29

lemma recovered_30 (N : ℕ) :
    helperForExample_3_5_2_xNValue N ∈ Set.Ioo (-1) 1 := by
  have hx_ge_half : (1 / 2 : ℝ) ≤ helperForExample_3_5_2_xNValue N :=
    helperForExample_3_5_2_xN_ge_half N
  have hx_pos : 0 < helperForExample_3_5_2_xNValue N := by
    linarith
  have hbasepos : (0 : ℝ) < (2 : ℝ) := by
    norm_num
  have hpowpos : 0 < (2 : ℝ) ^ (N + 1) := by
    exact pow_pos hbasepos _
  have hpos : 0 < (1 : ℝ) / (2 : ℝ) ^ (N + 1) := by
    exact one_div_pos.mpr hpowpos
  have hx_lt_one : helperForExample_3_5_2_xNValue N < 1 := by
    dsimp [helperForExample_3_5_2_xNValue]
    linarith
  have hx_gt_negone : (-1 : ℝ) < helperForExample_3_5_2_xNValue N := by
    linarith
  exact ⟨hx_gt_negone, hx_lt_one⟩
#print axioms recovered_30
alias «helperForExample_3_5_2_xN_mem» := recovered_30

lemma recovered_31 (N : ℕ) :
    ∃ x : {x : ℝ // x ∈ Set.Ioo (-1) 1},
      (1 / 2 : ℝ) ≤
        dist (seriesPartialSum geometricSeriesTermOnIoo N x) (geometricSeriesSumOnIoo x) := by
  let xNval : ℝ := helperForExample_3_5_2_xNValue N
  have hxN_mem : xNval ∈ Set.Ioo (-1) 1 := by
    simpa [xNval] using helperForExample_3_5_2_xN_mem N
  let xN : {x : ℝ // x ∈ Set.Ioo (-1) 1} := ⟨xNval, hxN_mem⟩
  refine ⟨xN, ?_⟩
  have hdist :
      dist (seriesPartialSum geometricSeriesTermOnIoo N xN) (geometricSeriesSumOnIoo xN) =
        |xNval ^ (N + 1) / (1 - xNval)| := by
    exact helperForExample_3_5_2_dist_to_limit_closedForm xN N
  have hx_ge_half : (1 / 2 : ℝ) ≤ xNval := by
    simpa [xNval] using helperForExample_3_5_2_xN_ge_half N
  have hx_nonneg : 0 ≤ xNval := by
    linarith
  have hnum_nonneg : 0 ≤ xNval ^ (N + 1) := by
    exact pow_nonneg hx_nonneg _
  have hx_lt_one : xNval < 1 := hxN_mem.2
  have hden_pos : 0 < 1 - xNval := by
    linarith
  have hden_nonneg : 0 ≤ 1 - xNval := le_of_lt hden_pos
  have hratio_nonneg : 0 ≤ xNval ^ (N + 1) / (1 - xNval) := by
    exact div_nonneg hnum_nonneg hden_nonneg
  have habs :
      |xNval ^ (N + 1) / (1 - xNval)| = xNval ^ (N + 1) / (1 - xNval) := by
    exact abs_of_nonneg hratio_nonneg
  have hhalf_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) := by
    linarith
  have hpow_le :
      (1 / 2 : ℝ) ^ (N + 1) ≤ xNval ^ (N + 1) := by
    exact pow_le_pow_left₀ hhalf_nonneg hx_ge_half (N + 1)
  have hpow_le' : (1 : ℝ) / (2 : ℝ) ^ (N + 1) ≤ xNval ^ (N + 1) := by
    simpa [one_div_pow] using hpow_le
  have hden_eq : 1 - xNval = (1 : ℝ) / (2 : ℝ) ^ (N + 1) := by
    dsimp [xNval, helperForExample_3_5_2_xNValue]
    ring
  have hineq : 1 - xNval ≤ xNval ^ (N + 1) := by
    simpa [hden_eq] using hpow_le'
  have hratio : (1 : ℝ) ≤ xNval ^ (N + 1) / (1 - xNval) := by
    exact (one_le_div hden_pos).2 hineq
  have hdist_ge_one : (1 : ℝ) ≤
      dist (seriesPartialSum geometricSeriesTermOnIoo N xN) (geometricSeriesSumOnIoo xN) := by
    have habs_le : (1 : ℝ) ≤ |xNval ^ (N + 1) / (1 - xNval)| := by
      simpa [habs] using hratio
    simpa [hdist] using habs_le
  linarith
#print axioms recovered_31
alias «helperForExample_3_5_2_counterexample_large_error» := recovered_31

theorem recovered_32 :
    seriesConverges geometricSeriesTermOnIoo geometricSeriesSumOnIoo
        SeriesConvergenceMode.pointwise ∧
      ¬ seriesConverges geometricSeriesTermOnIoo geometricSeriesSumOnIoo
        SeriesConvergenceMode.uniform := by
  refine ⟨helperForExample_3_5_2_pointwiseConvergence, ?_⟩
  intro huniform
  have hhalfpos : (0 : ℝ) < (1 / 2 : ℝ) := by
    norm_num
  have hε := (Metric.tendstoUniformly_iff).1 huniform (1 / 2 : ℝ) hhalfpos
  rcases Filter.eventually_atTop.1 hε with ⟨N, hN⟩
  rcases helperForExample_3_5_2_counterexample_large_error N with ⟨x, hx⟩
  have hN' : dist (geometricSeriesSumOnIoo x)
      (seriesPartialSum geometricSeriesTermOnIoo N x) < (1 / 2 : ℝ) :=
    hN N (le_rfl) x
  have hN'' :
      dist (seriesPartialSum geometricSeriesTermOnIoo N x) (geometricSeriesSumOnIoo x)
        < (1 / 2 : ℝ) := by
    simpa [dist_comm] using hN'
  exact (not_lt_of_ge hx) hN''
#print axioms recovered_32
alias «example352_pointwise_not_uniform» := recovered_32

theorem recovered_33 {X : Type*} [MetricSpace X]
    (f : ℕ → X → ℝ) (g : X → ℝ) :
    seriesConverges f g SeriesConvergenceMode.uniform →
      seriesConverges f g SeriesConvergenceMode.pointwise := by
  intro hunif
  simp [seriesConverges] at hunif ⊢
  intro x
  simpa using (TendstoUniformly.tendsto_at hunif x)
#print axioms recovered_33
alias «seriesConverges_pointwise_of_uniform» := recovered_33

def recovered_34 : Type := {x : ℝ // x ∈ Set.Ioo (-2 : ℝ) 1}

                                         

example : @recovered_34 = (by first | exact @_root_.example356_X | (apply _root_.example356_X <;> assumption) | (intros; apply _root_.example356_X <;> assumption)) := rfl
#print axioms recovered_34
abbrev example356_X : Type := {x : ℝ // x ∈ Set.Ioo (-2 : ℝ) 1}

                                         

def recovered_35 : example356_X → ℝ :=
  fun x => 2 * x.1

                                                    

example : @recovered_35 = (by first | exact @_root_.example356_f | (apply _root_.example356_f <;> assumption) | (intros; apply _root_.example356_f <;> assumption)) := rfl
#print axioms recovered_35
abbrev example356_f : example356_X → ℝ :=
  fun x => 2 * x.1

                                                    

lemma recovered_36 : IsBoundedRealFunction example356_f := by
  refine ⟨4, by norm_num, ?_⟩
  intro x
  have hx_lower : (-2 : ℝ) ≤ x.1 := le_of_lt x.2.1
  have hx_upper : x.1 ≤ 2 := by
    linarith [x.2.2]
  have hx_abs_le_two : |x.1| ≤ 2 :=
    (abs_le).2 ⟨hx_lower, hx_upper⟩
  calc
    |example356_f x| = |(2 : ℝ) * x.1| := by rfl
    _ = |(2 : ℝ)| * |x.1| := by
      rw [abs_mul]
    _ ≤ |(2 : ℝ)| * 2 :=
      mul_le_mul_of_nonneg_left hx_abs_le_two (abs_nonneg (2 : ℝ))
    _ = 4 := by norm_num
#print axioms recovered_36
alias «example356_f_bounded» := recovered_36

def recovered_37 : {f : example356_X → ℝ // IsBoundedRealFunction f} :=
  ⟨example356_f, example356_f_bounded⟩

                                              

example : @recovered_37 = (by first | exact @_root_.example356_f_boundedSubtype | (apply _root_.example356_f_boundedSubtype <;> assumption) | (intros; apply _root_.example356_f_boundedSubtype <;> assumption)) := rfl
#print axioms recovered_37
abbrev example356_f_boundedSubtype : {f : example356_X → ℝ // IsBoundedRealFunction f} :=
  ⟨example356_f, example356_f_bounded⟩

                                              

lemma recovered_38 (x : example356_X) :
    |example356_f x| ≤ 4 := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section05.0.example356_abs_value_le_four")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section05.0.example356_abs_value_le_four") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section05.0.example356_abs_value_le_four") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section05.0.example356_abs_value_le_four") <;> assumption

#print axioms recovered_38
alias «example356_abs_value_le_four» := recovered_38

lemma recovered_39 (a : ℝ) (ha : a < 4) :
    let δ : ℝ := min ((4 - a) / 4) 1
    (-2 + δ) ∈ Set.Ioo (-2 : ℝ) 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section05.0.example356_delta_point_mem_Ioo")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section05.0.example356_delta_point_mem_Ioo") (a := a) (ha := ha)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section05.0.example356_delta_point_mem_Ioo") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section05.0.example356_delta_point_mem_Ioo") <;> assumption

#print axioms recovered_39
alias «example356_delta_point_mem_Ioo» := recovered_39

lemma recovered_40 (a : ℝ) (ha : a < 4) :
    ∃ x : example356_X, a < |example356_f x| := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section05.0.example356_exists_abs_gt_of_lt_four")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section05.0.example356_exists_abs_gt_of_lt_four") (a := a) (ha := ha)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section05.0.example356_exists_abs_gt_of_lt_four") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section05.0.example356_exists_abs_gt_of_lt_four") <;> assumption

#print axioms recovered_40
alias «example356_exists_abs_gt_of_lt_four» := recovered_40

lemma recovered_41 :
    supNorm example356_f_boundedSubtype ≤ 4 := by
  have hx0_mem : (0 : ℝ) ∈ Set.Ioo (-2 : ℝ) 1 := by
    constructor <;> norm_num
  let x0 : example356_X := ⟨0, hx0_mem⟩
  have hne :
      (Set.range fun x : example356_X => |example356_f x|).Nonempty := by
    exact ⟨|example356_f x0|, ⟨x0, rfl⟩⟩
  have hupper :
      ∀ y ∈ Set.range (fun x : example356_X => |example356_f x|), y ≤ 4 := by
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact example356_abs_value_le_four x
  have hle :
      sSup (Set.range fun x : example356_X => |example356_f x|) ≤ 4 :=
    csSup_le hne hupper
  simpa [supNorm, example356_f_boundedSubtype] using hle
#print axioms recovered_41
alias «example356_supNorm_le_four» := recovered_41

theorem recovered_42 :
    supNorm example356_f_boundedSubtype = 4 := by
  refine le_antisymm example356_supNorm_le_four ?_
  by_contra hlt
  have hlt' : supNorm example356_f_boundedSubtype < 4 :=
    lt_of_not_ge hlt
  rcases example356_exists_abs_gt_of_lt_four
      (supNorm example356_f_boundedSubtype) hlt' with ⟨x, hxgt⟩
  have hxsup : |example356_f x| ≤ supNorm example356_f_boundedSubtype :=
    helperForText_3_5_4_abs_le_supNorm example356_f_boundedSubtype x
  exact (not_lt_of_ge hxsup) hxgt
#print axioms recovered_42
alias «example356_supNorm_eq» := recovered_42

def recovered_43 (r : ℝ) (n : ℕ) (x : {x : ℝ // x ∈ Set.Icc (-r) r}) : ℝ :=
  (x : ℝ) ^ n

                                                                            

example : @recovered_43 = (by first | exact @_root_.ReasLib.geometricSeriesTermOnIcc | (apply _root_.ReasLib.geometricSeriesTermOnIcc <;> assumption) | (intros; apply _root_.ReasLib.geometricSeriesTermOnIcc <;> assumption)) := rfl
#print axioms recovered_43
abbrev geometricSeriesTermOnIcc (r : ℝ) (n : ℕ) (x : {x : ℝ // x ∈ Set.Icc (-r) r}) : ℝ :=
  (x : ℝ) ^ n

                                                                            

noncomputable def recovered_44 (r : ℝ)
    (x : {x : ℝ // x ∈ Set.Icc (-r) r}) : ℝ :=
  (x : ℝ) / (1 - (x : ℝ))

                                                                

example : @recovered_44 = (by first | exact @_root_.ReasLib.geometricSeriesSumOnIcc | (apply _root_.ReasLib.geometricSeriesSumOnIcc <;> assumption) | (intros; apply _root_.ReasLib.geometricSeriesSumOnIcc <;> assumption)) := rfl
#print axioms recovered_44
noncomputable abbrev geometricSeriesSumOnIcc (r : ℝ)
    (x : {x : ℝ // x ∈ Set.Icc (-r) r}) : ℝ :=
  (x : ℝ) / (1 - (x : ℝ))

                                                                

lemma recovered_45 {r : ℝ}
    (x : {x : ℝ // x ∈ Set.Icc (-r) r}) :
    |(x : ℝ)| ≤ r := by
  exact (abs_le).2 x.2
#print axioms recovered_45
alias «helperForExample_3_5_8_abs_coe_le_r» := recovered_45

lemma recovered_46 {r : ℝ} (n : ℕ)
    (x : {x : ℝ // x ∈ Set.Icc (-r) r}) :
    |((x : ℝ) ^ n)| ≤ r ^ n := by
  first
  | exact _root_.ReasLib.geometricSeriesTermOnIcc_abs_le
  | exact _root_.ReasLib.geometricSeriesTermOnIcc_abs_le (r := r) (n := n) (x := x)
  | solve | apply _root_.ReasLib.geometricSeriesTermOnIcc_abs_le <;> assumption
  | solve | symm; apply _root_.ReasLib.geometricSeriesTermOnIcc_abs_le <;> assumption

#print axioms recovered_46
alias «helperForExample_3_5_8_abs_pow_le_r_pow» := recovered_46

lemma recovered_47 {r : ℝ} (hr0 : 0 < r)
    (n : ℕ) (h : IsBoundedRealFunction (geometricSeriesTermOnIcc r n)) :
    supNorm ⟨geometricSeriesTermOnIcc r n, h⟩ = r ^ n := by
  have hbdd :
      BddAbove
        (Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
          |geometricSeriesTermOnIcc r n x|) :=
    helperForText_3_5_4_bddAbove_range_abs (f := ⟨geometricSeriesTermOnIcc r n, h⟩)
  have hrmem : r ∈ Set.Icc (-r) r := by
    have hr0' : 0 ≤ r := le_of_lt hr0
    have hleft : -r ≤ r := neg_le_self hr0'
    exact ⟨hleft, le_rfl⟩
  let x0 : {x : ℝ // x ∈ Set.Icc (-r) r} := ⟨r, hrmem⟩
  have hne :
      (Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
        |geometricSeriesTermOnIcc r n x|).Nonempty := by
    refine ⟨|geometricSeriesTermOnIcc r n x0|, ?_⟩
    exact ⟨x0, rfl⟩
  have hupper :
      ∀ y ∈ Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
        |geometricSeriesTermOnIcc r n x|, y ≤ r ^ n := by
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact helperForExample_3_5_8_abs_pow_le_r_pow n x
  have hle :
      sSup (Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
          |geometricSeriesTermOnIcc r n x|) ≤ r ^ n :=
    csSup_le hne hupper
  have hx0mem :
      |geometricSeriesTermOnIcc r n x0| ∈
        Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
          |geometricSeriesTermOnIcc r n x| := by
    exact ⟨x0, rfl⟩
  have hnonneg : 0 ≤ r ^ n := by
    exact pow_nonneg (le_of_lt hr0) _
  have hx0val : |geometricSeriesTermOnIcc r n x0| = r ^ n := by
    simp [geometricSeriesTermOnIcc, x0, abs_of_nonneg hnonneg]
  have hge :
      r ^ n ≤
        sSup (Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
          |geometricSeriesTermOnIcc r n x|) := by
    have hle' :
        |geometricSeriesTermOnIcc r n x0| ≤
          sSup (Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
            |geometricSeriesTermOnIcc r n x|) :=
      le_csSup hbdd hx0mem
    simpa [hx0val] using hle'
  have hsup :
      sSup (Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
          |geometricSeriesTermOnIcc r n x|) = r ^ n := by
    exact le_antisymm hle hge
  simpa [supNorm] using hsup
#print axioms recovered_47
alias «helperForExample_3_5_8_supNorm_term_eq_r_pow» := recovered_47

lemma recovered_48 {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, x ^ (n + 1)) = x / (1 - x) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.geometricSeries_tsum_pow_succ_eq_div")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.geometricSeries_tsum_pow_succ_eq_div") (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.geometricSeries_tsum_pow_succ_eq_div") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.geometricSeries_tsum_pow_succ_eq_div") <;> assumption

#print axioms recovered_48
alias «helperForExample_3_5_8_tsum_pow_succ_eq_div» := recovered_48

theorem recovered_49 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ n, Continuous (geometricSeriesTermOnIcc r n)) ∧
    (∀ n, IsBoundedRealFunction (geometricSeriesTermOnIcc r n)) ∧
    (∀ n, ∃ h : IsBoundedRealFunction (geometricSeriesTermOnIcc r n),
      supNorm ⟨geometricSeriesTermOnIcc r n, h⟩ = r ^ n) ∧
    seriesConverges (geometricSeriesTermOnIcc r) (geometricSeriesSumOnIcc r)
      SeriesConvergenceMode.uniform ∧
    Continuous (geometricSeriesSumOnIcc r) ∧
    (seriesConverges geometricSeriesTermOnIoo geometricSeriesSumOnIoo
        SeriesConvergenceMode.pointwise ∧
      ¬ seriesConverges geometricSeriesTermOnIoo geometricSeriesSumOnIoo
        SeriesConvergenceMode.uniform) := by
  have hcont : ∀ n, Continuous (geometricSeriesTermOnIcc r n) := by
    intro n
    simpa [geometricSeriesTermOnIcc] using (continuous_subtype_val.pow n)
  have hbounded : ∀ n, IsBoundedRealFunction (geometricSeriesTermOnIcc r n) := by
    intro n
    refine ⟨r ^ n, ?_, ?_⟩
    · exact pow_nonneg (le_of_lt hr0) _
    · intro x
      exact helperForExample_3_5_8_abs_pow_le_r_pow n x
  have hsup :
      ∀ n, ∃ h : IsBoundedRealFunction (geometricSeriesTermOnIcc r n),
        supNorm ⟨geometricSeriesTermOnIcc r n, h⟩ = r ^ n := by
    intro n
    refine ⟨hbounded n, ?_⟩
    exact helperForExample_3_5_8_supNorm_term_eq_r_pow hr0 n (hbounded n)
  have hsum :
      Summable (fun n => supNorm ⟨geometricSeriesTermOnIcc r n, hbounded n⟩) := by
    have hgeom : Summable (fun n : ℕ => r ^ n) :=
      summable_geometric_of_lt_one (le_of_lt hr0) hr1
    refine hgeom.congr ?_
    intro n
    exact (helperForExample_3_5_8_supNorm_term_eq_r_pow hr0 n (hbounded n)).symm
  have hunif :
      TendstoUniformly (fun N => seriesPartialSum (geometricSeriesTermOnIcc r) N)
        (fun x => ∑' n, geometricSeriesTermOnIcc r (n + 1) x) Filter.atTop :=
    helperForTheorem_3_5_tendstoUniformly_seriesPartialSum_tsum
      (f := geometricSeriesTermOnIcc r) hbounded hsum
  have hsum_ident :
      (fun x => ∑' n, geometricSeriesTermOnIcc r (n + 1) x) =
        geometricSeriesSumOnIcc r := by
    funext x
    have hxabs : |(x : ℝ)| < 1 := by
      exact lt_of_le_of_lt (helperForExample_3_5_8_abs_coe_le_r x) hr1
    simpa [geometricSeriesTermOnIcc, geometricSeriesSumOnIcc] using
      (helperForExample_3_5_8_tsum_pow_succ_eq_div (x := (x : ℝ)) hxabs)
  have hunif' :
      TendstoUniformly (fun N => seriesPartialSum (geometricSeriesTermOnIcc r) N)
        (geometricSeriesSumOnIcc r) Filter.atTop := by
    simpa [hsum_ident] using hunif
  have hseries :
      seriesConverges (geometricSeriesTermOnIcc r) (geometricSeriesSumOnIcc r)
        SeriesConvergenceMode.uniform := by
    simpa [seriesConverges] using hunif'
  have hpartial :
      ∀ N, Continuous (seriesPartialSum (geometricSeriesTermOnIcc r) N) :=
    helperForTheorem_3_5_seriesPartialSum_continuous
      (f := geometricSeriesTermOnIcc r) hcont
  have hcontg : Continuous (geometricSeriesSumOnIcc r) := by
    have h_eventually :
        ∃ᶠ N in Filter.atTop,
          Continuous (seriesPartialSum (geometricSeriesTermOnIcc r) N) :=
      Filter.Frequently.of_forall hpartial
    exact TendstoUniformly.continuous hunif' h_eventually
  refine ⟨hcont, ?_⟩
  refine ⟨hbounded, ?_⟩
  refine ⟨hsup, ?_⟩
  refine ⟨hseries, ?_⟩
  refine ⟨hcontg, ?_⟩
  exact example352_pointwise_not_uniform
#print axioms recovered_49
alias «example358_uniform_convergence_geometric_on_Icc» := recovered_49
end Section05
end Chap03



end Recovery_F_a38213f00c41b851f98928fc
