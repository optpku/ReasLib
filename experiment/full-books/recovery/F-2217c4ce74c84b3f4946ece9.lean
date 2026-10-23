import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section02_part1
import ReasLib.Analysis.Analytic.IteratedSeries
import ReasLib.Analysis.Analytic.Subtype
import ReasLib.Analysis.Calculus.SubtypeDerivative
import ReasLib.Analysis.SpecialFunctions.Pow
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2217c4ce74c84b3f4946ece9

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



open Classical

section Chap04
section Section02

                                                                                                                                                                                                                                                                                                                                                                                                                  

def recovered_0 (E : Set ℝ) (f : E → ℝ) (a : E) : Prop :=
  (a : ℝ) ∈ interior E ∧
    ∃ r : ℝ, 0 < r ∧
        ∃ hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E,
        ∃ c : ℕ → ℝ,
          (∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
            Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n)) ∧
          ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
            f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n

                                                                                                                         

example : @recovered_0 = (by first | exact @_root_.IsRealAnalyticAt | (apply _root_.IsRealAnalyticAt <;> assumption) | (intros; apply _root_.IsRealAnalyticAt <;> assumption)) := rfl
#print axioms recovered_0

def recovered_1 (E : Set ℝ) (f : E → ℝ) : Prop :=
  IsOpen E ∧ ∀ a : E, IsRealAnalyticAt E f a

                                                                                             

example : @recovered_1 = (by first | exact @_root_.IsRealAnalyticOn | (apply _root_.IsRealAnalyticOn <;> assumption) | (intros; apply _root_.IsRealAnalyticOn <;> assumption)) := rfl
#print axioms recovered_1

def recovered_2 (E : Set ℝ) : Prop :=
  ∀ x ∈ E, x ∈ closure (E \ {x})

                                                                           

example : @recovered_2 = (by first | exact @_root_.HasNoIsolatedPoints | (apply _root_.HasNoIsolatedPoints <;> assumption) | (intros; apply _root_.HasNoIsolatedPoints <;> assumption)) := rfl
#print axioms recovered_2

noncomputable def recovered_3 (E : Set ℝ) (f : E → ℝ) : ℝ → ℝ :=
  fun x => if hx : x ∈ E then f ⟨x, hx⟩ else 0

                                                                                      

example : @recovered_3 = (by first | exact @_root_.SubtypeExtension | (apply _root_.SubtypeExtension <;> assumption) | (intros; apply _root_.SubtypeExtension <;> assumption)) := rfl
#print axioms recovered_3

noncomputable def recovered_4 (E : Set ℝ) (f : E → ℝ) : E → ℝ :=
  fun x => derivWithin (SubtypeExtension E f) E x

                                                                                               

example : @recovered_4 = (by first | exact @_root_.FirstDerivativeSub | (apply _root_.FirstDerivativeSub <;> assumption) | (intros; apply _root_.FirstDerivativeSub <;> assumption)) := rfl
#print axioms recovered_4

noncomputable def recovered_5 (E : Set ℝ) (f : E → ℝ) : ℕ → E → ℝ
  | 0 => f
  | n + 1 => FirstDerivativeSub E (IteratedDerivativeSub E f n)

                                                                                                                       

example : @recovered_5 = (by first | exact @_root_.IteratedDerivativeSub | (apply _root_.IteratedDerivativeSub <;> assumption) | (intros; apply _root_.IteratedDerivativeSub <;> assumption)) := by
  funext E f n
  cases n <;> rfl
#print axioms recovered_5

def recovered_6 (E : Set ℝ) (f : E → ℝ) : Prop :=
  ∀ x : E, DifferentiableWithinAt ℝ (SubtypeExtension E f) E (x : ℝ)

                                                            

                                                                   
                                                                                     
                                                                           
                                                                                         

                                                                                      
                                                  
  

example : @recovered_6 = (by first | exact @_root_.IsOnceDifferentiableSub | (apply _root_.IsOnceDifferentiableSub <;> assumption) | (intros; apply _root_.IsOnceDifferentiableSub <;> assumption)) := rfl
#print axioms recovered_6

def recovered_7 (E : Set ℝ) (f : E → ℝ) : ℕ → Prop :=
  fun k =>
    HasNoIsolatedPoints E ∧
      Nat.rec (motive := fun _ => Prop) True
        (fun n ih => IsOnceDifferentiableSub E (IteratedDerivativeSub E f n) ∧ ih) k

                                                                                         

example : @recovered_7 = (by first | exact @_root_.IsKTimesDifferentiableSub | (apply _root_.IsKTimesDifferentiableSub <;> assumption) | (intros; apply _root_.IsKTimesDifferentiableSub <;> assumption)) := rfl
#print axioms recovered_7

def recovered_8 (E : Set ℝ) (f : E → ℝ) : Prop :=
  ∀ k : ℕ, IsKTimesDifferentiableSub E f k

                                       

example : @recovered_8 = (by first | exact @_root_.IsSmoothSub | (apply _root_.IsSmoothSub <;> assumption) | (intros; apply _root_.IsSmoothSub <;> assumption)) := rfl
#print axioms recovered_8

def recovered_9 : ℝ → ℝ :=
  fun x => |x| ^ (3 : ℕ)

                                                                         

example : @recovered_9 = (by first | exact @_root_.Real.absCube | (apply _root_.Real.absCube <;> assumption) | (intros; apply _root_.Real.absCube <;> assumption)) := rfl
#print axioms recovered_9
abbrev absCube : ℝ → ℝ :=
  fun x => |x| ^ (3 : ℕ)

                                                                         

lemma recovered_10 :
    absCube = fun x : ℝ => |x| ^ (3 : ℝ) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Pow.0.Real.absCube_eq_absRpowThree")
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Pow.0.Real.absCube_eq_absRpowThree") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Pow.0.Real.absCube_eq_absRpowThree") <;> assumption

#print axioms recovered_10

lemma recovered_11 (x : ℝ) :
    HasDerivAt absCube (3 * x * |x|) x := by
  first
  | exact _root_.Real.hasDerivAt_absCube
  | exact _root_.Real.hasDerivAt_absCube (x := x)
  | solve | apply _root_.Real.hasDerivAt_absCube <;> assumption
  | solve | symm; apply _root_.Real.hasDerivAt_absCube <;> assumption

#print axioms recovered_11

lemma recovered_12 (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  first
  | exact _root_.Real.hasDerivAt_mul_abs
  | exact _root_.Real.hasDerivAt_mul_abs (x := x)
  | solve | apply _root_.Real.hasDerivAt_mul_abs <;> assumption
  | solve | symm; apply _root_.Real.hasDerivAt_mul_abs <;> assumption

#print axioms recovered_12

lemma recovered_13 (x : ℝ) :
    HasDerivAt (deriv absCube) (6 * |x|) x := by
  first
  | exact _root_.Real.hasDerivAt_deriv_absCube
  | exact _root_.Real.hasDerivAt_deriv_absCube (x := x)
  | solve | apply _root_.Real.hasDerivAt_deriv_absCube <;> assumption
  | solve | symm; apply _root_.Real.hasDerivAt_deriv_absCube <;> assumption

#print axioms recovered_13

lemma recovered_14 :
    ¬DifferentiableAt ℝ (fun x : ℝ => 6 * |x|) 0 := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Pow.0.Real.not_differentiableAt_six_mul_abs_zero")
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Pow.0.Real.not_differentiableAt_six_mul_abs_zero") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Pow.0.Real.not_differentiableAt_six_mul_abs_zero") <;> assumption

#print axioms recovered_14

theorem recovered_15 :
    Differentiable ℝ absCube ∧
      Differentiable ℝ (deriv absCube) ∧
        (∀ x : ℝ, deriv absCube x = 3 * x * |x|) ∧
          (∀ x : ℝ, deriv (deriv absCube) x = 6 * |x|) ∧
            ¬DifferentiableAt ℝ (deriv (deriv absCube)) 0 := by
  first
  | exact _root_.Real.absCube_twiceDifferentiable_and_not_threeTimesDifferentiableAt_zero
  | solve | apply _root_.Real.absCube_twiceDifferentiable_and_not_threeTimesDifferentiableAt_zero <;> assumption
  | solve | symm; apply _root_.Real.absCube_twiceDifferentiable_and_not_threeTimesDifferentiableAt_zero <;> assumption

#print axioms recovered_15

lemma recovered_16 (a r : ℝ) :
    HasNoIsolatedPoints (Set.Ioo (a - r) (a + r)) := by
  first
  | exact _root_.helperForProposition_4_2_2_interval_hasNoIsolatedPoints
  | exact _root_.helperForProposition_4_2_2_interval_hasNoIsolatedPoints (a := a) (r := r)
  | solve | apply _root_.helperForProposition_4_2_2_interval_hasNoIsolatedPoints <;> assumption
  | solve | symm; apply _root_.helperForProposition_4_2_2_interval_hasNoIsolatedPoints <;> assumption

#print axioms recovered_16

lemma recovered_17
    (c : ℕ → ℝ) (a x : ℝ) :
    (fun n : ℕ =>
      c (n + 0) *
        ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) *
          (x - a) ^ n) =
      (fun n : ℕ => c n * (x - a) ^ n) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.Subtype.0.SubtypePowerSeries.seriesTerm_zero")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.Subtype.0.SubtypePowerSeries.seriesTerm_zero") (c := c) (a := a) (x := x)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.Subtype.0.SubtypePowerSeries.seriesTerm_zero") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.Subtype.0.SubtypePowerSeries.seriesTerm_zero") <;> assumption

#print axioms recovered_17

lemma recovered_18
    {a r : ℝ} (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hc :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
      Summable
          (fun n : ℕ =>
            c (n + 0) *
              ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) *
                (x - a) ^ n) ∧
        IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f 0 ⟨x, hx⟩ =
          ∑' n : ℕ,
            c (n + 0) *
              ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) *
                (x - a) ^ n := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.Subtype.0.SubtypePowerSeries.seriesFormula_zero")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.Subtype.0.SubtypePowerSeries.seriesFormula_zero") (a := a) (r := r) (f := f) (c := c) (hc := hc)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.Subtype.0.SubtypePowerSeries.seriesFormula_zero") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.Subtype.0.SubtypePowerSeries.seriesFormula_zero") <;> assumption

#print axioms recovered_18

lemma recovered_19
    (E : Set ℝ) (f : E → ℝ) :
    ∀ k x (hx : x ∈ E),
      IteratedDerivativeSub E f k ⟨x, hx⟩ =
        iteratedDerivWithin k (SubtypeExtension E f) E x := by
  first
  | exact _root_.helperForProposition_4_2_2_iteratedDerivativeSub_eq_iteratedDerivWithin
  | exact _root_.helperForProposition_4_2_2_iteratedDerivativeSub_eq_iteratedDerivWithin (E := E) (f := f)
  | solve | apply _root_.helperForProposition_4_2_2_iteratedDerivativeSub_eq_iteratedDerivWithin <;> assumption
  | solve | symm; apply _root_.helperForProposition_4_2_2_iteratedDerivativeSub_eq_iteratedDerivWithin <;> assumption

#print axioms recovered_19

lemma recovered_20
    {E : Set ℝ} (f : E → ℝ)
    (hcont : ContDiffOn ℝ ⊤ (SubtypeExtension E f) E)
    (hunique : UniqueDiffOn ℝ E) :
    ∀ n : ℕ, IsOnceDifferentiableSub E (IteratedDerivativeSub E f n) := by
  first
  | exact _root_.isOnceDifferentiableSub_iteratedDerivativeSub_of_contDiffOn
  | exact _root_.isOnceDifferentiableSub_iteratedDerivativeSub_of_contDiffOn (E := E) (f := f) (hcont := hcont) (hunique := hunique)
  | solve | apply _root_.isOnceDifferentiableSub_iteratedDerivativeSub_of_contDiffOn <;> assumption
  | solve | symm; apply _root_.isOnceDifferentiableSub_iteratedDerivativeSub_of_contDiffOn <;> assumption

#print axioms recovered_20

lemma recovered_21
    {E : Set ℝ} (f : E → ℝ) (hNoIso : HasNoIsolatedPoints E)
    (hOnce : ∀ n : ℕ, IsOnceDifferentiableSub E (IteratedDerivativeSub E f n)) :
    ∀ k : ℕ, IsKTimesDifferentiableSub E f k := by
  first
  | exact _root_.isKTimesDifferentiableSub_of_allOnceDifferentiable
  | exact _root_.isKTimesDifferentiableSub_of_allOnceDifferentiable (E := E) (f := f) (hNoIso := hNoIso) (hOnce := hOnce)
  | solve | apply _root_.isKTimesDifferentiableSub_of_allOnceDifferentiable <;> assumption
  | solve | symm; apply _root_.isKTimesDifferentiableSub_of_allOnceDifferentiable <;> assumption

#print axioms recovered_21

lemma recovered_22
    {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hc :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    HasFPowerSeriesWithinOnBall
      (SubtypeExtension (Set.Ioo (a - r) (a + r)) f)
      (FormalMultilinearSeries.ofScalars ℝ c)
      (Set.Ioo (a - r) (a + r)) a (ENNReal.ofReal r) := by
  first
  | exact _root_.helperForProposition_4_2_2_hasFPowerSeriesWithinOnBall_of_seriesData
  | exact _root_.helperForProposition_4_2_2_hasFPowerSeriesWithinOnBall_of_seriesData (a := a) (r := r) (hr := hr) (f := f) (c := c) (hc := hc)
  | solve | apply _root_.helperForProposition_4_2_2_hasFPowerSeriesWithinOnBall_of_seriesData <;> assumption
  | solve | symm; apply _root_.helperForProposition_4_2_2_hasFPowerSeriesWithinOnBall_of_seriesData <;> assumption

#print axioms recovered_22

lemma recovered_23
    (c : ℕ → ℝ) (k n : ℕ) :
    (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries (k + 1)).coeff n)
      (fun _ : Fin (k + 1) => (1 : ℝ))
      =
    (n + 1 : ℝ) *
      (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries k).coeff (n + 1))
        (fun _ : Fin k => (1 : ℝ)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.IteratedSeries.0.FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_coeff_one_succ")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.IteratedSeries.0.FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_coeff_one_succ") (c := c) (k := k) (n := n)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.IteratedSeries.0.FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_coeff_one_succ") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.IteratedSeries.0.FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_coeff_one_succ") <;> assumption

#print axioms recovered_23

lemma recovered_24
    (c : ℕ → ℝ) (k n : ℕ) :
    (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries k).coeff n)
      (fun _ : Fin k => (1 : ℝ))
      =
    c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) := by
  first
  | exact _root_.FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_coeff_one
  | exact _root_.FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_coeff_one (c := c) (k := k) (n := n)
  | solve | apply _root_.FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_coeff_one <;> assumption
  | solve | symm; apply _root_.FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_coeff_one <;> assumption

#print axioms recovered_24

lemma recovered_25
    (c : ℕ → ℝ) (k n : ℕ) (y : ℝ) :
    (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries k n)
      (fun _ : Fin n => y))
      (fun _ : Fin k => (1 : ℝ))
      = c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * y ^ n := by
  first
  | exact _root_.FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_apply
  | exact _root_.FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_apply (c := c) (k := k) (n := n) (y := y)
  | solve | apply _root_.FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_apply <;> assumption
  | solve | symm; apply _root_.FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_apply <;> assumption

#print axioms recovered_25

lemma recovered_26
    {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hc :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    ∀ k x (hx : x ∈ Set.Ioo (a - r) (a + r)),
      Summable
          (fun n : ℕ =>
            c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * (x - a) ^ n) ∧
        iteratedDerivWithin k (SubtypeExtension (Set.Ioo (a - r) (a + r)) f)
          (Set.Ioo (a - r) (a + r)) x =
          ∑' n : ℕ,
            c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * (x - a) ^ n := by
  first
  | exact _root_.helperForProposition_4_2_2_iteratedDerivWithin_series_formula
  | exact _root_.helperForProposition_4_2_2_iteratedDerivWithin_series_formula (a := a) (r := r) (hr := hr) (f := f) (c := c) (hc := hc)
  | solve | apply _root_.helperForProposition_4_2_2_iteratedDerivWithin_series_formula <;> assumption
  | solve | symm; apply _root_.helperForProposition_4_2_2_iteratedDerivWithin_series_formula <;> assumption

#print axioms recovered_26

lemma recovered_27
    {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hc :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    ∀ n : ℕ,
      IsOnceDifferentiableSub (Set.Ioo (a - r) (a + r))
        (IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f n) := by
  first
  | exact _root_.isOnceDifferentiableSub_iteratedDerivativeSub_of_series
  | exact _root_.isOnceDifferentiableSub_iteratedDerivativeSub_of_series (a := a) (r := r) (hr := hr) (f := f) (c := c) (hc := hc)
  | solve | apply _root_.isOnceDifferentiableSub_iteratedDerivativeSub_of_series <;> assumption
  | solve | symm; apply _root_.isOnceDifferentiableSub_iteratedDerivativeSub_of_series <;> assumption

#print axioms recovered_27

theorem recovered_28
    {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ)
    (hseries :
      ∃ c : ℕ → ℝ,
        ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
          Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
            f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    ∃ c : ℕ → ℝ,
      (∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) ∧
      ∀ k : ℕ,
        IsKTimesDifferentiableSub (Set.Ioo (a - r) (a + r)) f k ∧
          ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
            Summable
              (fun n : ℕ =>
                c (n + k) *
                  ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) *
                    (x - a) ^ n) ∧
              IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f k ⟨x, hx⟩ =
                ∑' n : ℕ,
                  c (n + k) *
                    ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) *
                      (x - a) ^ n := by
  first
  | exact _root_.realAnalyticOnInterval_iteratedDerivative_eq_powerSeries
  | exact _root_.realAnalyticOnInterval_iteratedDerivative_eq_powerSeries (a := a) (r := r) (hr := hr) (f := f) (hseries := hseries)
  | solve | apply _root_.realAnalyticOnInterval_iteratedDerivative_eq_powerSeries <;> assumption
  | solve | symm; apply _root_.realAnalyticOnInterval_iteratedDerivative_eq_powerSeries <;> assumption

#print axioms recovered_28
end Section02
end Chap04



end Recovery_F_2217c4ce74c84b3f4946ece9
