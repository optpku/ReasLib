import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section07_part1
import ReasLib.Analysis.Calculus.IntervalExtension
import ReasLib.Analysis.Calculus.UniformLimitExamples
import ReasLib.Analysis.Calculus.UniformLimitsDeriv
import ReasLib.Analysis.Normed.SupNormOn
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_60243eaa653e53698a1f3070

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



section Chap03
section Section07

                                                                     

noncomputable def recovered_0 (n : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * Real.sin ((n : ℝ) * x)

                                         

example : @recovered_0 = (by first | exact @_root_.sinScaledSeq | (apply _root_.sinScaledSeq <;> assumption) | (intros; apply _root_.sinScaledSeq <;> assumption)) := rfl
#print axioms recovered_0

def recovered_1 : ℝ → ℝ := fun _ => 0

                                                                         

example : @recovered_1 = (by first | exact @_root_.sinScaledLimit | (apply _root_.sinScaledLimit <;> assumption) | (intros; apply _root_.sinScaledLimit <;> assumption)) := rfl
#print axioms recovered_1

lemma recovered_2 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (Real.sqrt (n : ℝ))⁻¹ < ε := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitExamples.0.eventually_inv_sqrt_natCast_lt")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitExamples.0.eventually_inv_sqrt_natCast_lt") (ε := ε) (hε := hε)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitExamples.0.eventually_inv_sqrt_natCast_lt") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitExamples.0.eventually_inv_sqrt_natCast_lt") <;> assumption

#print axioms recovered_2

lemma recovered_3 (n : ℕ) (x : ℝ) :
    ‖sinScaledSeq n x - sinScaledLimit x‖ ≤ (Real.sqrt (n : ℝ))⁻¹ := by
  first
  | exact _root_.norm_sinScaledSeq_le_inv_sqrt
  | exact _root_.norm_sinScaledSeq_le_inv_sqrt (n := n) (x := x)
  | solve | apply _root_.norm_sinScaledSeq_le_inv_sqrt <;> assumption
  | solve | symm; apply _root_.norm_sinScaledSeq_le_inv_sqrt <;> assumption

#print axioms recovered_3

lemma recovered_4 (n : ℕ) (x : ℝ) :
    deriv (sinScaledSeq n) x =
      (Real.sqrt (n : ℝ))⁻¹ * (Real.cos ((n : ℝ) * x) * (n : ℝ)) := by
  first
  | exact _root_.deriv_sinScaledSeq
  | exact _root_.deriv_sinScaledSeq (n := n) (x := x)
  | solve | apply _root_.deriv_sinScaledSeq <;> assumption
  | solve | symm; apply _root_.deriv_sinScaledSeq <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    ¬ Filter.Tendsto (fun n : ℕ => deriv (sinScaledSeq n) 0) Filter.atTop
        (nhds (deriv sinScaledLimit 0)) := by
  first
  | exact _root_.helperForProposition_3_19_not_tendsto_deriv_at_zero
  | solve | apply _root_.helperForProposition_3_19_not_tendsto_deriv_at_zero <;> assumption
  | solve | symm; apply _root_.helperForProposition_3_19_not_tendsto_deriv_at_zero <;> assumption

#print axioms recovered_5

theorem recovered_6 :
    TendstoUniformlyOn sinScaledSeq sinScaledLimit Filter.atTop
        (Set.Icc (0 : ℝ) (2 * Real.pi)) ∧
      ¬ (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        Filter.Tendsto (fun n => deriv (sinScaledSeq n) x) Filter.atTop
          (nhds (deriv sinScaledLimit x))) ∧
      ¬ TendstoUniformlyOn (fun n x => deriv (sinScaledSeq n) x) (fun x => deriv sinScaledLimit x)
        Filter.atTop (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  first
  | exact _root_.proposition_3_19
  | solve | apply _root_.proposition_3_19 <;> assumption
  | solve | symm; apply _root_.proposition_3_19 <;> assumption

#print axioms recovered_6

noncomputable def recovered_7 (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (1 / (n : ℝ) ^ 2 + x ^ 2)

                                          

example : @recovered_7 = (by first | exact @_root_.sqrtShiftedSeq | (apply _root_.sqrtShiftedSeq <;> assumption) | (intros; apply _root_.sqrtShiftedSeq <;> assumption)) := rfl
#print axioms recovered_7

def recovered_8 : ℝ → ℝ := fun x => |x|

                                                                                       

example : @recovered_8 = (by first | exact @_root_.absFun | (apply _root_.absFun <;> assumption) | (intros; apply _root_.absFun <;> assumption)) := rfl
#print axioms recovered_8

lemma recovered_9 :
    sqrtShiftedSeq 0 = absFun := by
  first
  | exact _root_.sqrtShiftedSeq_zero
  | solve | apply _root_.sqrtShiftedSeq_zero <;> assumption
  | solve | symm; apply _root_.sqrtShiftedSeq_zero <;> assumption

#print axioms recovered_9

lemma recovered_10 :
    ¬ DifferentiableAt ℝ absFun 0 := by
  first
  | exact _root_.helperForProposition_3_20_not_differentiableAt_absFun_zero
  | solve | apply _root_.helperForProposition_3_20_not_differentiableAt_absFun_zero <;> assumption
  | solve | symm; apply _root_.helperForProposition_3_20_not_differentiableAt_absFun_zero <;> assumption

#print axioms recovered_10

lemma recovered_11 :
    Set.Icc (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := by
  first
  | exact _root_.helperForProposition_3_20_Icc_mem_nhds_zero
  | solve | apply _root_.helperForProposition_3_20_Icc_mem_nhds_zero <;> assumption
  | solve | symm; apply _root_.helperForProposition_3_20_Icc_mem_nhds_zero <;> assumption

#print axioms recovered_11

lemma recovered_12 :
    ¬ DifferentiableOn ℝ absFun (Set.Icc (-1 : ℝ) 1) := by
  first
  | exact _root_.helperForProposition_3_20_not_differentiableOn_absFun_Icc
  | solve | apply _root_.helperForProposition_3_20_not_differentiableOn_absFun_Icc <;> assumption
  | solve | symm; apply _root_.helperForProposition_3_20_not_differentiableOn_absFun_Icc <;> assumption

#print axioms recovered_12

lemma recovered_13 :
    ¬ DifferentiableOn ℝ (sqrtShiftedSeq 0) (Set.Icc (-1 : ℝ) 1) := by
  first
  | exact _root_.helperForProposition_3_20_not_differentiableOn_sqrtShiftedSeq_zero
  | solve | apply _root_.helperForProposition_3_20_not_differentiableOn_sqrtShiftedSeq_zero <;> assumption
  | solve | symm; apply _root_.helperForProposition_3_20_not_differentiableOn_sqrtShiftedSeq_zero <;> assumption

#print axioms recovered_13

lemma recovered_14 :
    ¬ (∀ n, DifferentiableOn ℝ (sqrtShiftedSeq n) (Set.Icc (-1 : ℝ) 1)) := by
  first
  | exact _root_.helperForProposition_3_20_not_forall_differentiableOn
  | solve | apply _root_.helperForProposition_3_20_not_forall_differentiableOn <;> assumption
  | solve | symm; apply _root_.helperForProposition_3_20_not_forall_differentiableOn <;> assumption

#print axioms recovered_14

lemma recovered_15 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ)⁻¹ < ε := by
  first
  | exact _root_.helperForProposition_3_20_eventually_inv_lt
  | exact _root_.helperForProposition_3_20_eventually_inv_lt (ε := ε) (hε := hε)
  | solve | apply _root_.helperForProposition_3_20_eventually_inv_lt <;> assumption
  | solve | symm; apply _root_.helperForProposition_3_20_eventually_inv_lt <;> assumption

#print axioms recovered_15

lemma recovered_16 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ((n + 1 : ℝ)⁻¹ < ε) := by
  first
  | exact _root_.helperForProposition_3_20_eventually_inv_succ_lt
  | exact _root_.helperForProposition_3_20_eventually_inv_succ_lt (ε := ε) (hε := hε)
  | solve | apply _root_.helperForProposition_3_20_eventually_inv_succ_lt <;> assumption
  | solve | symm; apply _root_.helperForProposition_3_20_eventually_inv_succ_lt <;> assumption

#print axioms recovered_16

lemma recovered_17 (n : ℕ) (x : ℝ) :
    ‖sqrtShiftedSeq n x - absFun x‖ ≤ (n : ℝ)⁻¹ := by
  first
  | exact _root_.norm_sqrtShiftedSeq_sub_abs_le_inv
  | exact _root_.norm_sqrtShiftedSeq_sub_abs_le_inv (n := n) (x := x)
  | solve | apply _root_.norm_sqrtShiftedSeq_sub_abs_le_inv <;> assumption
  | solve | symm; apply _root_.norm_sqrtShiftedSeq_sub_abs_le_inv <;> assumption

#print axioms recovered_17

lemma recovered_18 (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    (1 / (n : ℝ) ^ 2 + x ^ 2) ≠ 0 := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitExamples.0.sqrtShiftedSeq_inner_ne_zero")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitExamples.0.sqrtShiftedSeq_inner_ne_zero") (n := n) (hn := hn) (x := x)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitExamples.0.sqrtShiftedSeq_inner_ne_zero") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitExamples.0.sqrtShiftedSeq_inner_ne_zero") <;> assumption

#print axioms recovered_18

lemma recovered_19
    (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    DifferentiableAt ℝ (sqrtShiftedSeq n) x := by
  first
  | exact _root_.differentiableAt_sqrtShiftedSeq
  | exact _root_.differentiableAt_sqrtShiftedSeq (n := n) (hn := hn) (x := x)
  | solve | apply _root_.differentiableAt_sqrtShiftedSeq <;> assumption
  | solve | symm; apply _root_.differentiableAt_sqrtShiftedSeq <;> assumption

#print axioms recovered_19

lemma recovered_20
    (n : ℕ) (hn : 1 ≤ n) :
    DifferentiableOn ℝ (sqrtShiftedSeq n) (Set.Icc (-1 : ℝ) 1) := by
  first
  | exact _root_.helperForProposition_3_20_differentiableOn_sqrtShiftedSeq_of_one_le
  | exact _root_.helperForProposition_3_20_differentiableOn_sqrtShiftedSeq_of_one_le (n := n) (hn := hn)
  | solve | apply _root_.helperForProposition_3_20_differentiableOn_sqrtShiftedSeq_of_one_le <;> assumption
  | solve | symm; apply _root_.helperForProposition_3_20_differentiableOn_sqrtShiftedSeq_of_one_le <;> assumption

#print axioms recovered_20

lemma recovered_21 (n : ℕ) :
    DifferentiableOn ℝ (sqrtShiftedSeq (n + 1)) (Set.Icc (-1 : ℝ) 1) := by
  first
  | exact _root_.helperForProposition_3_20_differentiableOn_sqrtShiftedSeq_succ
  | exact _root_.helperForProposition_3_20_differentiableOn_sqrtShiftedSeq_succ (n := n)
  | solve | apply _root_.helperForProposition_3_20_differentiableOn_sqrtShiftedSeq_succ <;> assumption
  | solve | symm; apply _root_.helperForProposition_3_20_differentiableOn_sqrtShiftedSeq_succ <;> assumption

#print axioms recovered_21

theorem recovered_22 :
    TendstoUniformlyOn sqrtShiftedSeq absFun Filter.atTop (Set.Icc (-1 : ℝ) 1) ∧
      (∀ n, 1 ≤ n → DifferentiableOn ℝ (sqrtShiftedSeq n) (Set.Icc (-1 : ℝ) 1)) ∧
        ¬ DifferentiableAt ℝ absFun 0 := by
  first
  | exact _root_.proposition_3_20
  | solve | apply _root_.proposition_3_20 <;> assumption
  | solve | symm; apply _root_.proposition_3_20 <;> assumption

#print axioms recovered_22

lemma recovered_23
    {a b : ℝ} (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (h_diff_cont : ∀ n, 1 ≤ n → ContinuousOn (fun x => deriv (f n) x) (Set.Icc a b))
    (h_unif : TendstoUniformlyOn (fun n x => deriv (f n) x) g Filter.atTop (Set.Icc a b)) :
    ContinuousOn g (Set.Icc a b) := by
  first
  | exact _root_.helperForTheorem_3_9_continuousOn_g_Icc
  | exact _root_.helperForTheorem_3_9_continuousOn_g_Icc (a := a) (b := b) (f := f) (g := g) (h_diff_cont := h_diff_cont) (h_unif := h_unif)
  | solve | apply _root_.helperForTheorem_3_9_continuousOn_g_Icc <;> assumption
  | solve | symm; apply _root_.helperForTheorem_3_9_continuousOn_g_Icc <;> assumption

#print axioms recovered_23

lemma recovered_24
    {a b x x0 : ℝ} (ha : a ≤ b) (hx : x ∈ Set.Icc a b) (hx0 : x0 ∈ Set.Icc a b) :
    |x - x0| ≤ b - a := by
  first
  | exact _root_.helperForTheorem_3_9_abs_sub_le_interval_length
  | exact _root_.helperForTheorem_3_9_abs_sub_le_interval_length (a := a) (b := b) (x := x) (x0 := x0) (ha := ha) (hx := hx) (hx0 := hx0)
  | solve | apply _root_.helperForTheorem_3_9_abs_sub_le_interval_length <;> assumption
  | solve | symm; apply _root_.helperForTheorem_3_9_abs_sub_le_interval_length <;> assumption

#print axioms recovered_24

lemma recovered_25
    {a b : ℝ} (f : ℕ → ℝ → ℝ)
    (h_diff : ∀ n, 1 ≤ n → DifferentiableOn ℝ (f n) (Set.Icc a b))
    (h_diff_cont : ∀ n, 1 ≤ n → ContinuousOn (fun x => deriv (f n) x) (Set.Icc a b))
    {n : ℕ} (hn : 1 ≤ n) {x0 x : ℝ}
    (hx0 : x0 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    f n x - f n x0 = ∫ t in x0..x, deriv (f n) t := by
  first
  | exact _root_.helperForTheorem_3_9_sub_eq_integral_deriv
  | exact _root_.helperForTheorem_3_9_sub_eq_integral_deriv (a := a) (b := b) (f := f) (h_diff := h_diff) (h_diff_cont := h_diff_cont) (n := n) (hn := hn) (x0 := x0) (x := x) (hx0 := hx0) (hx := hx)
  | solve | apply _root_.helperForTheorem_3_9_sub_eq_integral_deriv <;> assumption
  | solve | symm; apply _root_.helperForTheorem_3_9_sub_eq_integral_deriv <;> assumption

#print axioms recovered_25

lemma recovered_26
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ) (g gExt : ℝ → ℝ) {n : ℕ}
    {x0 x δ : ℝ}
    (h_gExt_eq : ∀ t ∈ Set.Icc a b, gExt t = g t)
    (h_bound : ∀ t ∈ Set.Icc a b, ‖deriv (f n) t - g t‖ ≤ δ)
    (hδ_nonneg : 0 ≤ δ)
    (hx0 : x0 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    ‖∫ t in x0..x, (deriv (f n) t - gExt t)‖ ≤ δ * (b - a) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitsDeriv.0.UniformLimitsDeriv.integral_error_bound")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitsDeriv.0.UniformLimitsDeriv.integral_error_bound") (a := a) (b := b) (ha := ha) (f := f) (g := g) (gExt := gExt) (n := n) (x0 := x0) (x := x) (δ := δ) (h_gExt_eq := h_gExt_eq) (h_bound := h_bound) (hδ_nonneg := hδ_nonneg) (hx0 := hx0) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitsDeriv.0.UniformLimitsDeriv.integral_error_bound") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitsDeriv.0.UniformLimitsDeriv.integral_error_bound") <;> assumption

#print axioms recovered_26

lemma recovered_27
    {a b : ℝ} (f : ℕ → ℝ → ℝ) (gExt : ℝ → ℝ)
    (h_diff : ∀ n, 1 ≤ n → DifferentiableOn ℝ (f n) (Set.Icc a b))
    (h_diff_cont : ∀ n, 1 ≤ n → ContinuousOn (fun x => deriv (f n) x) (Set.Icc a b))
    {n : ℕ} (hn : 1 ≤ n) {x0 x l : ℝ}
    (hx0 : x0 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (h_int_gExt : IntervalIntegrable gExt MeasureTheory.volume x0 x) :
    dist (f n x) (l + ∫ t in x0..x, gExt t) ≤
      dist (f n x0) l + ‖∫ t in x0..x, (deriv (f n) t - gExt t)‖ := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitsDeriv.0.UniformLimitsDeriv.dist_le_base_error_add_integral_error")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitsDeriv.0.UniformLimitsDeriv.dist_le_base_error_add_integral_error") (a := a) (b := b) (f := f) (gExt := gExt) (h_diff := h_diff) (h_diff_cont := h_diff_cont) (n := n) (hn := hn) (x0 := x0) (x := x) (l := l) (hx0 := hx0) (hx := hx) (h_int_gExt := h_int_gExt)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitsDeriv.0.UniformLimitsDeriv.dist_le_base_error_add_integral_error") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.UniformLimitsDeriv.0.UniformLimitsDeriv.dist_le_base_error_add_integral_error") <;> assumption

#print axioms recovered_27

theorem recovered_28
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (h_diff : ∀ n, 1 ≤ n → DifferentiableOn ℝ (f n) (Set.Icc a b))
    (h_diff_cont : ∀ n, 1 ≤ n → ContinuousOn (fun x => deriv (f n) x) (Set.Icc a b))
    (h_unif : TendstoUniformlyOn (fun n x => deriv (f n) x) g Filter.atTop (Set.Icc a b))
    (hx0 :
      ∃ x0 ∈ Set.Icc a b, ∃ l,
        Filter.Tendsto (fun n => f n x0) Filter.atTop (nhds l)) :
    ∃ f_lim : ℝ → ℝ,
      DifferentiableOn ℝ f_lim (Set.Icc a b) ∧
        TendstoUniformlyOn f f_lim Filter.atTop (Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b, deriv f_lim x = g x := by
  first
  | exact _root_.uniformLimit_of_uniformlyConvergentDerivatives
  | exact _root_.uniformLimit_of_uniformlyConvergentDerivatives (a := a) (b := b) (ha := ha) (f := f) (g := g) (h_diff := h_diff) (h_diff_cont := h_diff_cont) (h_unif := h_unif) (hx0 := hx0)
  | solve | apply _root_.uniformLimit_of_uniformlyConvergentDerivatives <;> assumption
  | solve | symm; apply _root_.uniformLimit_of_uniformlyConvergentDerivatives <;> assumption

#print axioms recovered_28

noncomputable def recovered_29 {α β : Type*} [NormedAddCommGroup β] (s : Set α) (f : α → β) : ℝ :=
  sSup ((fun x => ‖f x‖) '' s)

                                                                                     
                          

example : @recovered_29 = (by first | exact @_root_.supNormOn | (apply _root_.supNormOn <;> assumption) | (intros; apply _root_.supNormOn <;> assumption)) := rfl
#print axioms recovered_29

lemma recovered_30
    {a b : ℝ} (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖deriv (f (n + 1)) x‖ ≤
      supNormOn (Set.Icc a b) (fun y => deriv (f (n + 1)) y) := by
  first
  | exact _root_.helperForTheorem_3_10_norm_deriv_le_supNormOn
  | exact _root_.helperForTheorem_3_10_norm_deriv_le_supNormOn (a := a) (b := b) (f := f) (h_diff_cont := h_diff_cont) (n := n) (x := x) (hx := hx)
  | solve | apply _root_.helperForTheorem_3_10_norm_deriv_le_supNormOn <;> assumption
  | solve | symm; apply _root_.helperForTheorem_3_10_norm_deriv_le_supNormOn <;> assumption

#print axioms recovered_30

lemma recovered_31
    {a b : ℝ} (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (h_summable :
      Summable
        (fun n : ℕ =>
          supNormOn (Set.Icc a b) (fun x => deriv (f (n + 1)) x))) :
    TendstoUniformlyOn
      (fun N x => (Finset.range N).sum (fun n => deriv (f (n + 1)) x))
      (fun x => tsum (fun n : ℕ => deriv (f (n + 1)) x))
      Filter.atTop (Set.Icc a b) := by
  first
  | exact _root_.helperForTheorem_3_10_tendstoUniformlyOn_derivSeries
  | exact _root_.helperForTheorem_3_10_tendstoUniformlyOn_derivSeries (a := a) (b := b) (f := f) (h_diff_cont := h_diff_cont) (h_summable := h_summable)
  | solve | apply _root_.helperForTheorem_3_10_tendstoUniformlyOn_derivSeries <;> assumption
  | solve | symm; apply _root_.helperForTheorem_3_10_tendstoUniformlyOn_derivSeries <;> assumption

#print axioms recovered_31

noncomputable def recovered_32
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ) (x0 : ℝ) (N : ℕ) : ℝ → ℝ :=
  fun x =>
    (Finset.range N).sum (fun n => f (n + 1) x0) +
      ∫ t in x0..x,
        Set.IccExtend ha
          (fun y : Set.Icc a b =>
            (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) t

                                                                                     

example : @recovered_32 = (by first | exact @_root_.helperForTheorem_3_10_liftedPartialSum | (apply _root_.helperForTheorem_3_10_liftedPartialSum <;> assumption) | (intros; apply _root_.helperForTheorem_3_10_liftedPartialSum <;> assumption)) := rfl
#print axioms recovered_32

lemma recovered_33
    {a b : ℝ} (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (N : ℕ) :
    Continuous
      (fun y : Set.Icc a b =>
        (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.IntervalExtension.0.IntervalExtension.continuous_derivPartialSum_restrict")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.IntervalExtension.0.IntervalExtension.continuous_derivPartialSum_restrict") (a := a) (b := b) (f := f) (h_diff_cont := h_diff_cont) (N := N)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.IntervalExtension.0.IntervalExtension.continuous_derivPartialSum_restrict") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.IntervalExtension.0.IntervalExtension.continuous_derivPartialSum_restrict") <;> assumption

#print axioms recovered_33

lemma recovered_34
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (x0 : ℝ) (N : ℕ) (x : ℝ) :
    HasDerivAt
      (helperForTheorem_3_10_liftedPartialSum ha f x0 N)
      (Set.IccExtend ha
        (fun y : Set.Icc a b =>
          (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) x)
      x := by
  first
  | exact _root_.hasDerivAt_derivPartialSumExtension
  | exact _root_.hasDerivAt_derivPartialSumExtension (a := a) (b := b) (ha := ha) (f := f) (h_diff_cont := h_diff_cont) (x0 := x0) (N := N) (x := x)
  | solve | apply _root_.hasDerivAt_derivPartialSumExtension <;> assumption
  | solve | symm; apply _root_.hasDerivAt_derivPartialSumExtension <;> assumption

#print axioms recovered_34

lemma recovered_35
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (x0 : ℝ) (N : ℕ) (x : ℝ) :
    deriv (helperForTheorem_3_10_liftedPartialSum ha f x0 N) x =
      Set.IccExtend ha
        (fun y : Set.Icc a b =>
          (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) x := by
  first
  | exact _root_.deriv_derivPartialSumExtension
  | exact _root_.deriv_derivPartialSumExtension (a := a) (b := b) (ha := ha) (f := f) (h_diff_cont := h_diff_cont) (x0 := x0) (N := N) (x := x)
  | solve | apply _root_.deriv_derivPartialSumExtension <;> assumption
  | solve | symm; apply _root_.deriv_derivPartialSumExtension <;> assumption

#print axioms recovered_35

lemma recovered_36
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (x0 : ℝ) (N : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    deriv (helperForTheorem_3_10_liftedPartialSum ha f x0 N) x =
      (Finset.range N).sum (fun n => deriv (f (n + 1)) x) := by
  first
  | exact _root_.helperForTheorem_3_10_deriv_liftedPartialSum_on_Icc
  | exact _root_.helperForTheorem_3_10_deriv_liftedPartialSum_on_Icc (a := a) (b := b) (ha := ha) (f := f) (h_diff_cont := h_diff_cont) (x0 := x0) (N := N) (x := x) (hx := hx)
  | solve | apply _root_.helperForTheorem_3_10_deriv_liftedPartialSum_on_Icc <;> assumption
  | solve | symm; apply _root_.helperForTheorem_3_10_deriv_liftedPartialSum_on_Icc <;> assumption

#print axioms recovered_36

lemma recovered_37
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (x0 : ℝ) (N : ℕ) :
    DifferentiableOn ℝ (helperForTheorem_3_10_liftedPartialSum ha f x0 N) (Set.Icc a b) := by
  first
  | exact _root_.helperForTheorem_3_10_differentiableOn_liftedPartialSum
  | exact _root_.helperForTheorem_3_10_differentiableOn_liftedPartialSum (a := a) (b := b) (ha := ha) (f := f) (h_diff_cont := h_diff_cont) (x0 := x0) (N := N)
  | solve | apply _root_.helperForTheorem_3_10_differentiableOn_liftedPartialSum <;> assumption
  | solve | symm; apply _root_.helperForTheorem_3_10_differentiableOn_liftedPartialSum <;> assumption

#print axioms recovered_37

lemma recovered_38
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (x0 : ℝ) (N : ℕ) :
    ContinuousOn
      (fun x => deriv (helperForTheorem_3_10_liftedPartialSum ha f x0 N) x)
      (Set.Icc a b) := by
  first
  | exact _root_.helperForTheorem_3_10_continuousOn_deriv_liftedPartialSum
  | exact _root_.helperForTheorem_3_10_continuousOn_deriv_liftedPartialSum (a := a) (b := b) (ha := ha) (f := f) (h_diff_cont := h_diff_cont) (x0 := x0) (N := N)
  | solve | apply _root_.helperForTheorem_3_10_continuousOn_deriv_liftedPartialSum <;> assumption
  | solve | symm; apply _root_.helperForTheorem_3_10_continuousOn_deriv_liftedPartialSum <;> assumption

#print axioms recovered_38

lemma recovered_39
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff : ∀ n : ℕ, DifferentiableOn ℝ (f (n + 1)) (Set.Icc a b))
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    {x0 x : ℝ} (hx0 : x0 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) (N : ℕ) :
    helperForTheorem_3_10_liftedPartialSum ha f x0 N x =
      (Finset.range N).sum (fun n => f (n + 1) x) := by
  first
  | exact _root_.helperForTheorem_3_10_lifted_eq_rawPartialSum_on_Icc
  | exact _root_.helperForTheorem_3_10_lifted_eq_rawPartialSum_on_Icc (a := a) (b := b) (ha := ha) (f := f) (h_diff := h_diff) (h_diff_cont := h_diff_cont) (x0 := x0) (x := x) (hx0 := hx0) (hx := hx) (N := N)
  | solve | apply _root_.helperForTheorem_3_10_lifted_eq_rawPartialSum_on_Icc <;> assumption
  | solve | symm; apply _root_.helperForTheorem_3_10_lifted_eq_rawPartialSum_on_Icc <;> assumption

#print axioms recovered_39
end Section07
end Chap03



end Recovery_F_60243eaa653e53698a1f3070
