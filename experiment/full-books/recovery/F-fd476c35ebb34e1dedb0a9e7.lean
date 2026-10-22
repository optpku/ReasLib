import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap03.section05
import ReasLib.Analysis.SpecialFunctions.Trigonometric
import ReasLib.Analysis.SpecificLimits.Real
import ReasLib.Topology.Order.LimitAtInfinity
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fd476c35ebb34e1dedb0a9e7

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



open Filter

section Chap03
section Section05

                                                                                          
                                                                                              
                                                                                           
                                                                                          
                                                                                          

def recovered_0 (S : Set ℝ) : Prop :=
  ∀ M : ℝ, ∃ x ∈ S, M ≤ x

                                                                                              
                   

example : @recovered_0 = (by first | exact @_root_.IsCofinal | (apply _root_.IsCofinal <;> assumption) | (intros; apply _root_.IsCofinal <;> assumption)) := rfl
#print axioms recovered_0
abbrev book_clusterPoint_atTop (S : Set ℝ) : Prop :=
  ∀ M : ℝ, ∃ x ∈ S, M ≤ x

                                                                                              
                   

def recovered_1 (S : Set ℝ) : Prop :=
  ∀ M : ℝ, ∃ x ∈ S, x ≤ M

                                                                                                 
                   

example : @recovered_1 = (by first | exact @_root_.IsCoinitial | (apply _root_.IsCoinitial <;> assumption) | (intros; apply _root_.IsCoinitial <;> assumption)) := rfl
#print axioms recovered_1
abbrev book_clusterPoint_atBot (S : Set ℝ) : Prop :=
  ∀ M : ℝ, ∃ x ∈ S, x ≤ M

                                                                                                 
                   

lemma recovered_2 {S : Set ℝ} :
    book_clusterPoint_atTop S ↔ ¬ BddAbove S := by
  first
  | exact _root_.not_bddAbove_iff_isCofinal
  | exact _root_.not_bddAbove_iff_isCofinal (S := S)
  | solve | apply _root_.not_bddAbove_iff_isCofinal <;> assumption
  | solve | symm; apply _root_.not_bddAbove_iff_isCofinal <;> assumption

#print axioms recovered_2
alias «book_clusterPoint_atTop_iff_not_bddAbove» := recovered_2

lemma recovered_3 {S : Set ℝ} :
    book_clusterPoint_atBot S ↔ ¬ BddBelow S := by
  constructor
  · intro hS
    refine (not_bddBelow_iff).2 ?_
    intro M
    obtain ⟨x, hxS, hxle⟩ := hS (M - 1)
    refine ⟨x, hxS, ?_⟩
    have hlt : M - 1 < M := by linarith
    exact lt_of_le_of_lt hxle hlt
  · intro hS
    have hS' : ∀ M, ∃ x ∈ S, x < M := (not_bddBelow_iff).1 hS
    intro M
    obtain ⟨x, hxS, hxlt⟩ := hS' M
    exact ⟨x, hxS, le_of_lt hxlt⟩
#print axioms recovered_3
alias «book_clusterPoint_atBot_iff_not_bddBelow» := recovered_3

def recovered_4 (S : Set ℝ) (f : S → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℝ, ∀ x : S, M ≤ (x : ℝ) → |f x - L| < ε

                                                                                              
                                                                                           

example : @recovered_4 = (by first | exact @_root_.book_tendsto_atTop | (apply _root_.book_tendsto_atTop <;> assumption) | (intros; apply _root_.book_tendsto_atTop <;> assumption)) := rfl
#print axioms recovered_4
abbrev book_tendsto_atTop (S : Set ℝ) (f : S → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℝ, ∀ x : S, M ≤ (x : ℝ) → |f x - L| < ε

                                                                                              
                                                                                           

def recovered_5 (S : Set ℝ) (f : S → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℝ, ∀ x : S, (x : ℝ) ≤ M → |f x - L| < ε

                                                                                             
                                                                                  

example : @recovered_5 = (by first | exact @_root_.book_tendsto_atBot | (apply _root_.book_tendsto_atBot <;> assumption) | (intros; apply _root_.book_tendsto_atBot <;> assumption)) := rfl
#print axioms recovered_5
abbrev book_tendsto_atBot (S : Set ℝ) (f : S → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℝ, ∀ x : S, (x : ℝ) ≤ M → |f x - L| < ε

                                                                                             
                                                                                  

lemma recovered_6 {S : Set ℝ} {f : S → ℝ} {L : ℝ}
    (hS : book_clusterPoint_atTop S) :
    book_tendsto_atTop S f L ↔ Tendsto f atTop (nhds L) := by
  first
  | exact _root_.Real.tendsto_subtype_atTop_iff
  | exact _root_.Real.tendsto_subtype_atTop_iff (S := S) (f := f) (L := L) (hS := hS)
  | solve | apply _root_.Real.tendsto_subtype_atTop_iff <;> assumption
  | solve | symm; apply _root_.Real.tendsto_subtype_atTop_iff <;> assumption

#print axioms recovered_6
alias «book_tendsto_atTop_iff_tendsto» := recovered_6

lemma recovered_7 {S : Set ℝ} {f : S → ℝ} {L : ℝ}
    (hS : book_clusterPoint_atBot S) :
    book_tendsto_atBot S f L ↔ Tendsto f atBot (nhds L) := by
  first
  | exact _root_.Real.tendsto_subtype_atBot_iff
  | exact _root_.Real.tendsto_subtype_atBot_iff (S := S) (f := f) (L := L) (hS := hS)
  | solve | apply _root_.Real.tendsto_subtype_atBot_iff <;> assumption
  | solve | symm; apply _root_.Real.tendsto_subtype_atBot_iff <;> assumption

#print axioms recovered_7
alias «book_tendsto_atBot_iff_tendsto» := recovered_7

lemma recovered_8 {S : Set ℝ} {f : S → ℝ} {L₁ L₂ : ℝ}
    (hS : book_clusterPoint_atTop S)
    (h₁ : book_tendsto_atTop S f L₁) (h₂ : book_tendsto_atTop S f L₂) : L₁ = L₂ := by
  first
  | exact _root_.Real.tendsto_subtype_atTop_unique
  | exact _root_.Real.tendsto_subtype_atTop_unique (S := S) (f := f) (L₁ := L₁) (L₂ := L₂) (hS := hS) (h₁ := h₁) (h₂ := h₂)
  | solve | apply _root_.Real.tendsto_subtype_atTop_unique <;> assumption
  | solve | symm; apply _root_.Real.tendsto_subtype_atTop_unique <;> assumption

#print axioms recovered_8
alias «limit_atTop_unique» := recovered_8

lemma recovered_9 {S : Set ℝ} {f : S → ℝ} {L₁ L₂ : ℝ}
    (hS : book_clusterPoint_atBot S)
    (h₁ : book_tendsto_atBot S f L₁) (h₂ : book_tendsto_atBot S f L₂) : L₁ = L₂ := by
  first
  | exact _root_.Real.tendsto_subtype_atBot_unique
  | exact _root_.Real.tendsto_subtype_atBot_unique (S := S) (f := f) (L₁ := L₁) (L₂ := L₂) (hS := hS) (h₁ := h₁) (h₂ := h₂)
  | solve | apply _root_.Real.tendsto_subtype_atBot_unique <;> assumption
  | solve | symm; apply _root_.Real.tendsto_subtype_atBot_unique <;> assumption

#print axioms recovered_9
alias «limit_atBot_unique» := recovered_9

lemma recovered_10 :
    Tendsto (fun x : ℝ => (1 : ℝ) / (|x| + 1)) atTop (nhds 0) ∧
      Tendsto (fun x : ℝ => (1 : ℝ) / (|x| + 1)) atBot (nhds 0) := by
  first
  | exact _root_.Real.tendsto_one_div_abs_add_one
  | solve | apply _root_.Real.tendsto_one_div_abs_add_one <;> assumption
  | solve | symm; apply _root_.Real.tendsto_one_div_abs_add_one <;> assumption

#print axioms recovered_10
alias «example_3_5_3» := recovered_10

lemma recovered_11 (c : ℝ) :
    Tendsto (fun n : ℕ => (2 : ℝ) * (n : ℝ) + c) atTop atTop := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.tendsto_linear_shift_atTop")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.tendsto_linear_shift_atTop") (c := c)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.tendsto_linear_shift_atTop") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.tendsto_linear_shift_atTop") <;> assumption

#print axioms recovered_11
alias «tendsto_linear_shift_atTop» := recovered_11

lemma recovered_12 (n : ℕ) :
    Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1 / 2)) = 1 := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.sin_pi_two_n_add_half")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.sin_pi_two_n_add_half") (n := n)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.sin_pi_two_n_add_half") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.sin_pi_two_n_add_half") <;> assumption

#print axioms recovered_12
alias «sin_pi_two_n_add_half» := recovered_12

lemma recovered_13 (n : ℕ) :
    Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 3 / 2)) = -1 := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.sin_pi_two_n_add_three_halves")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.sin_pi_two_n_add_three_halves") (n := n)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.sin_pi_two_n_add_three_halves") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.sin_pi_two_n_add_three_halves") <;> assumption

#print axioms recovered_13
alias «sin_pi_two_n_add_three_halves» := recovered_13

lemma recovered_14 :
    ¬ ∃ L : ℝ, Tendsto (fun x : ℝ => Real.sin (Real.pi * x)) atTop (nhds L) := by
  first
  | exact _root_.Real.not_exists_tendsto_sin_pi_mul_atTop
  | solve | apply _root_.Real.not_exists_tendsto_sin_pi_mul_atTop <;> assumption
  | solve | symm; apply _root_.Real.not_exists_tendsto_sin_pi_mul_atTop <;> assumption

#print axioms recovered_14
alias «example_3_5_4_limit_does_not_exist» := recovered_14

lemma recovered_15 :
    Tendsto (fun n : ℕ => Real.sin (Real.pi * n)) atTop (nhds 0) := by
  first
  | exact _root_.Real.tendsto_sin_pi_mul_nat
  | solve | apply _root_.Real.tendsto_sin_pi_mul_nat <;> assumption
  | solve | symm; apply _root_.Real.tendsto_sin_pi_mul_nat <;> assumption

#print axioms recovered_15
alias «example_3_5_4_sequence_limit» := recovered_15

lemma recovered_16 {S : Set ℝ} {f : S → ℝ} {L : ℝ}
    (_hS : book_clusterPoint_atTop S) :
    book_tendsto_atTop S f L ↔
      ∀ x : ℕ → S, Tendsto (fun n => (x n : ℝ)) atTop atTop →
        Tendsto (fun n => f (x n)) atTop (nhds L) := by
  first
  | exact _root_.Real.tendsto_subtype_atTop_iff_seq_tendsto
  | exact _root_.Real.tendsto_subtype_atTop_iff_seq_tendsto (S := S) (f := f) (L := L) (_hS := _hS)
  | solve | apply _root_.Real.tendsto_subtype_atTop_iff_seq_tendsto <;> assumption
  | solve | symm; apply _root_.Real.tendsto_subtype_atTop_iff_seq_tendsto <;> assumption

#print axioms recovered_16
alias «lemma_3_5_5» := recovered_16

def recovered_17 (S : Set ℝ) (f : S → ℝ) : Prop :=
  ∀ N : ℝ, ∃ M : ℝ, ∀ x : S, M ≤ (x : ℝ) → N < f x

                                                                                                  
                                

example : @recovered_17 = (by first | exact @_root_.book_tendsto_atTop_top | (apply _root_.book_tendsto_atTop_top <;> assumption) | (intros; apply _root_.book_tendsto_atTop_top <;> assumption)) := rfl
#print axioms recovered_17
abbrev book_tendsto_atTop_top (S : Set ℝ) (f : S → ℝ) : Prop :=
  ∀ N : ℝ, ∃ M : ℝ, ∀ x : S, M ≤ (x : ℝ) → N < f x

                                                                                                  
                                

lemma recovered_18 {S : Set ℝ} {f : S → ℝ}
    (hS : book_clusterPoint_atTop S) :
    book_tendsto_atTop_top S f ↔ Tendsto f atTop (atTop : Filter ℝ) := by
  first
  | exact _root_.Real.tendsto_subtype_atTop_atTop_iff
  | exact _root_.Real.tendsto_subtype_atTop_atTop_iff (S := S) (f := f) (hS := hS)
  | solve | apply _root_.Real.tendsto_subtype_atTop_atTop_iff <;> assumption
  | solve | symm; apply _root_.Real.tendsto_subtype_atTop_atTop_iff <;> assumption

#print axioms recovered_18
alias «book_tendsto_atTop_top_iff_tendsto» := recovered_18

lemma recovered_19 {x : ℝ} (hx : 1 ≤ x) :
    (1 + x ^ 2) / (1 + x) ≥ x / 2 := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.Real.0.Real.one_add_sq_div_one_add_lower_bound")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.Real.0.Real.one_add_sq_div_one_add_lower_bound") (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.Real.0.Real.one_add_sq_div_one_add_lower_bound") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.Real.0.Real.one_add_sq_div_one_add_lower_bound") <;> assumption

#print axioms recovered_19
alias «example_3_5_7_lower_bound» := recovered_19

lemma recovered_20 (N : ℝ) :
    (∀ᶠ x : ℝ in atTop, N < x / 2) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.Real.0.Real.eventually_half_gt_atTop")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.Real.0.Real.eventually_half_gt_atTop") (N := N)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.Real.0.Real.eventually_half_gt_atTop") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.Real.0.Real.eventually_half_gt_atTop") <;> assumption

#print axioms recovered_20
alias «example_3_5_7_half_eventually» := recovered_20

lemma recovered_21 :
    Tendsto (fun x : ℝ => (1 + x ^ 2) / (1 + x)) atTop (atTop : Filter ℝ) := by
  first
  | exact _root_.Real.tendsto_one_add_sq_div_one_add_atTop
  | solve | apply _root_.Real.tendsto_one_add_sq_div_one_add_atTop <;> assumption
  | solve | symm; apply _root_.Real.tendsto_one_add_sq_div_one_add_atTop <;> assumption

#print axioms recovered_21
alias «example_3_5_7» := recovered_21

lemma recovered_22 {A B : Set ℝ} {f : ℝ → ℝ} {g : ℝ → EReal}
    {a b : ℝ} {c : EReal}
    (_ha : ClusterPt a (Filter.principal A)) (_hb : ClusterPt b (Filter.principal B))
    (hf_map : Set.MapsTo f A B)
    (hf : Tendsto f (nhdsWithin a A) (nhds b))
    (hg : Tendsto g (nhdsWithin b B) (nhds c))
    (_hbmem : b ∈ B → g b = c) :
    Tendsto (fun x => g (f x)) (nhdsWithin a A) (nhds c) := by
  first
  | exact _root_.proposition_3_5_8
  | exact _root_.proposition_3_5_8 (A := A) (B := B) (f := f) (g := g) (a := a) (b := b) (c := c) (_ha := _ha) (_hb := _hb) (hf_map := hf_map) (hf := hf) (hg := hg) (_hbmem := _hbmem)
  | solve | apply _root_.proposition_3_5_8 <;> assumption
  | solve | symm; apply _root_.proposition_3_5_8 <;> assumption

#print axioms recovered_22
alias «proposition_3_5_8» := recovered_22

lemma recovered_23 (M : ℝ) :
    (∀ᶠ x : ℝ in atTop, -x ^ 2 + x ≤ M) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.Real.0.Real.eventually_neg_sq_add_le")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.Real.0.Real.eventually_neg_sq_add_le") (M := M)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.Real.0.Real.eventually_neg_sq_add_le") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.Real.0.Real.eventually_neg_sq_add_le") <;> assumption

#print axioms recovered_23
alias «neg_quad_eventually_le» := recovered_23

lemma recovered_24 :
    Tendsto (fun x : ℝ => -x ^ 2 + x) atTop atBot := by
  first
  | exact _root_.Real.tendsto_neg_sq_add_atTop_atBot
  | solve | apply _root_.Real.tendsto_neg_sq_add_atTop_atBot <;> assumption
  | solve | symm; apply _root_.Real.tendsto_neg_sq_add_atTop_atBot <;> assumption

#print axioms recovered_24
alias «tendsto_neg_quad_atTop_atBot» := recovered_24

lemma recovered_25 :
    Tendsto (fun x : ℝ => Real.exp (-x ^ 2 + x)) atTop (nhds 0) := by
  first
  | exact _root_.Real.tendsto_exp_neg_sq_add_atTop
  | solve | apply _root_.Real.tendsto_exp_neg_sq_add_atTop <;> assumption
  | solve | symm; apply _root_.Real.tendsto_exp_neg_sq_add_atTop <;> assumption

#print axioms recovered_25
alias «example_3_5_9» := recovered_25
end Section05
end Chap03



end Recovery_F_fd476c35ebb34e1dedb0a9e7
