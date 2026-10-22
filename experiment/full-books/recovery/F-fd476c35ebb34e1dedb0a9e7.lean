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
  refine Filter.tendsto_atTop.2 ?_
  intro B
  obtain ⟨N, hN⟩ := exists_nat_ge ((B - c) / 2)
  refine Filter.eventually_atTop.2 ?_
  refine ⟨N, ?_⟩
  intro n hn
  have hNreal : (B - c) / 2 ≤ (n : ℝ) := by
    have hN' : (B - c) / 2 ≤ (N : ℝ) := by exact_mod_cast hN
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact hN'.trans hn'
  have hmul : B - c ≤ (2 : ℝ) * (n : ℝ) := by
    have :=
        mul_le_mul_of_nonneg_left hNreal (by norm_num : (0 : ℝ) ≤ (2 : ℝ))
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  have : B ≤ (2 : ℝ) * (n : ℝ) + c := by
    have := add_le_add_right hmul c
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  simpa using this

#print axioms recovered_11
alias «tendsto_linear_shift_atTop» := recovered_11

lemma recovered_12 (n : ℕ) :
    Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1 / 2)) = 1 := by
  have hcos_even : Real.cos (Real.pi * ((2 : ℝ) * (n : ℝ))) = 1 := by
    have h := Real.cos_nat_mul_pi (2 * n)
    have hpow' : ((-1 : ℝ) ^ 2) ^ n = 1 := by simp [pow_two]
    have hpow := (pow_mul (-1 : ℝ) 2 n).trans hpow'
    simpa [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc, hpow] using h
  have hsin_add :
      Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ)) + Real.pi / 2) =
        Real.cos (Real.pi * ((2 : ℝ) * (n : ℝ))) := by
    have := Real.sin_add (Real.pi * ((2 : ℝ) * (n : ℝ))) (Real.pi / 2)
    simpa [Real.sin_pi_div_two, Real.cos_pi_div_two, add_comm, add_left_comm,
      add_assoc, mul_comm, mul_left_comm, mul_assoc, zero_mul, zero_add,
      one_mul] using this
  have hpi : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by
    simp [div_eq_mul_inv]
  have harg :
      Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1 / 2)) =
        Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ)) + Real.pi / 2) := by
    have harg_eq :
        Real.pi * ((2 : ℝ) * (n : ℝ) + 1 / 2) =
          Real.pi * ((2 : ℝ) * (n : ℝ)) + Real.pi / 2 := by
      simpa [hpi] using
        (mul_add Real.pi ((2 : ℝ) * (n : ℝ)) (1 / 2))
    exact congrArg Real.sin harg_eq
  calc
    Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1 / 2))
        = Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ)) + Real.pi / 2) := harg
    _ = Real.cos (Real.pi * ((2 : ℝ) * (n : ℝ))) := hsin_add
    _ = 1 := hcos_even

#print axioms recovered_12
alias «sin_pi_two_n_add_half» := recovered_12

lemma recovered_13 (n : ℕ) :
    Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 3 / 2)) = -1 := by
  have hcos_int : Real.cos (Real.pi * ((2 : ℝ) * (n : ℝ) + 1)) = -1 := by
    have h := Real.cos_nat_mul_pi (2 * n + 1)
    have hpow_even : (-1 : ℝ) ^ (2 * n) = 1 := by
      have hpow' : ((-1 : ℝ) ^ 2) ^ n = 1 := by simp [pow_two]
      exact (pow_mul (-1 : ℝ) 2 n).trans hpow'
    have hpow_odd' : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
      simpa [Nat.succ_eq_add_one, hpow_even] using
        (pow_succ (-1 : ℝ) (2 * n))
    have hpow_odd : (-1 : ℝ) ^ (n * 2 + 1) = -1 := by
      simpa [Nat.mul_comm] using hpow_odd'
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm, mul_left_comm,
      mul_assoc, Nat.mul_comm, hpow_odd] using h
  have hcos_pi_two : Real.cos (Real.pi / 2) = 0 := by
    simp
  have hsin_pi_two : Real.sin (Real.pi / 2) = 1 := by
    simp
  have hsin_add :
      Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1) + Real.pi / 2) =
        Real.cos (Real.pi * ((2 : ℝ) * (n : ℝ) + 1)) := by
    have := Real.sin_add (Real.pi * ((2 : ℝ) * (n : ℝ) + 1)) (Real.pi / 2)
    simpa [Real.sin_pi_div_two, Real.cos_pi_div_two, add_comm, add_left_comm,
      add_assoc, mul_comm, mul_left_comm, mul_assoc, zero_mul, zero_add,
      one_mul] using this
  have hpi : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by
    simp [div_eq_mul_inv]
  have harg :
      Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 3 / 2)) =
        Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1) + Real.pi / 2) := by
    have hthree :
        (2 : ℝ) * (n : ℝ) + 3 / 2 =
          ((2 : ℝ) * (n : ℝ) + 1) + 1 / 2 := by
      ring
    have hmul :
        Real.pi * (((2 : ℝ) * (n : ℝ) + 1) + 1 / 2) =
          Real.pi * ((2 : ℝ) * (n : ℝ) + 1) + Real.pi / 2 := by
      simpa [hpi] using
        (mul_add Real.pi ((2 : ℝ) * (n : ℝ) + 1) (1 / 2))
    have harg_eq :
        Real.pi * ((2 : ℝ) * (n : ℝ) + 3 / 2) =
          Real.pi * ((2 : ℝ) * (n : ℝ) + 1) + Real.pi / 2 := by
      simpa [hthree] using hmul
    exact congrArg Real.sin harg_eq
  calc
    Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 3 / 2))
        = Real.sin (Real.pi * ((2 : ℝ) * (n : ℝ) + 1) + Real.pi / 2) := harg
    _ = Real.cos (Real.pi * ((2 : ℝ) * (n : ℝ) + 1)) := hsin_add
    _ = -1 := hcos_int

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
  have hpos : 0 < 1 + x := by linarith
  have hxquad' : 0 ≤ (x - 1 / 2) ^ 2 + 7 / 4 :=
    add_nonneg (sq_nonneg _) (by norm_num)
  have hxquad : 0 ≤ x ^ 2 - x + 2 := by
    convert hxquad' using 1
    · ring
  have hdiff : 2 * (1 + x ^ 2) - x * (1 + x) = x ^ 2 - x + 2 := by ring
  have hxineq : x * (1 + x) ≤ 2 * (1 + x ^ 2) := by
    have hnonneg : 0 ≤ 2 * (1 + x ^ 2) - x * (1 + x) := by
      simpa [hdiff] using hxquad
    exact sub_nonneg.mp hnonneg
  have hxhalf : (x / 2) * (1 + x) ≤ 1 + x ^ 2 := by
    have hxmul :=
      (mul_le_mul_of_nonneg_right hxineq (by norm_num : (0 : ℝ) ≤ (1 / 2)))
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hxmul
  have hne : (1 + x) ≠ 0 := ne_of_gt hpos
  have hxhalf' :
      (x / 2) * (1 + x) ≤ ((1 + x ^ 2) / (1 + x)) * (1 + x) := by
    simpa [div_eq_mul_inv, hne, mul_comm, mul_left_comm, mul_assoc] using hxhalf
  exact le_of_mul_le_mul_right hxhalf' hpos

#print axioms recovered_19
alias «example_3_5_7_lower_bound» := recovered_19

lemma recovered_20 (N : ℝ) :
    (∀ᶠ x : ℝ in atTop, N < x / 2) := by
  refine Filter.eventually_atTop.2 ?_
  refine ⟨2 * (N + 1), ?_⟩
  intro x hx
  have hx_half : N + 1 ≤ x / 2 := by
    have hx_mul : (N + 1) * 2 ≤ x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hx
    have hx_mul' :
        ((N + 1) * 2) * (1 / 2) ≤ x * (1 / 2) :=
      mul_le_mul_of_nonneg_right hx_mul (by norm_num : (0 : ℝ) ≤ (1 / 2))
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hx_mul'
  have hNlt : N < N + 1 := by linarith
  exact hNlt.trans_le hx_half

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
  refine Filter.eventually_atTop.2 ?_
  refine ⟨|M| + 1, ?_⟩
  intro x hx
  have h_abs_le : |M| ≤ x - 1 := by
    have hx' := sub_le_sub_right hx (1 : ℝ)
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hx'
  have hx_nonneg : 0 ≤ x := by
    have hB : 0 ≤ |M| + 1 := by
      exact add_nonneg (abs_nonneg M) (by norm_num)
    exact hB.trans hx
  have hx_mul₁ :
      (|M| + 1) * |M| ≤ x * |M| :=
    mul_le_mul_of_nonneg_right hx (abs_nonneg M)
  have hx_mul₂ :
      x * |M| ≤ x * (x - 1) :=
    mul_le_mul_of_nonneg_left h_abs_le hx_nonneg
  have h_mul : (|M| + 1) * |M| ≤ x * (x - 1) := hx_mul₁.trans hx_mul₂
  have h_abs_le_mul : |M| ≤ (|M| + 1) * |M| := by
    have h_abs_nonneg : 0 ≤ |M| := abs_nonneg M
    have h_one_le : (1 : ℝ) ≤ |M| + 1 := by
      have := h_abs_nonneg
      linarith
    have hmul :=
      mul_le_mul_of_nonneg_left h_one_le h_abs_nonneg
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have hx_sq : |M| ≤ x ^ 2 - x := by
    calc
      |M| ≤ (|M| + 1) * |M| := h_abs_le_mul
      _ ≤ x * (x - 1) := h_mul
      _ = x ^ 2 - x := by ring
  have hx_neg : -x ^ 2 + x ≤ -|M| := by
    have := neg_le_neg hx_sq
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  exact hx_neg.trans (neg_abs_le M)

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
