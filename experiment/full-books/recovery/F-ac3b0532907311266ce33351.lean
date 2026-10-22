import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section01
import ReasLib.Analysis.PSeries
import ReasLib.Analysis.Real.Sequence
import ReasLib.Analysis.SpecificLimits.Real
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ac3b0532907311266ce33351



open scoped BigOperators
open Metric

section Chap02
section Section01

                                                                           
                                                                         
                                                                            
                                                                           
                                                                             

abbrev recovered_0 : Type :=
  ℕ → ℝ

                                                                    

example : @recovered_0 = (by first | exact @_root_.RealSequence | (apply _root_.RealSequence <;> assumption) | (intros; apply _root_.RealSequence <;> assumption)) := rfl
#print axioms recovered_0
abbrev RealSequence : Type :=
  ℕ → ℝ

                                                                    

def recovered_1 (x : RealSequence) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, |x n| ≤ B

                                                  

example : @recovered_1 = (by first | exact @_root_.BoundedSequence | (apply _root_.BoundedSequence <;> assumption) | (intros; apply _root_.BoundedSequence <;> assumption)) := rfl
#print axioms recovered_1
abbrev BoundedSequence (x : RealSequence) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, |x n| ≤ B

                                                  

def recovered_2 (x : RealSequence) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, B ≤ x n

                                                  

example : @recovered_2 = (by first | exact @_root_.BoundedBelowSequence | (apply _root_.BoundedBelowSequence <;> assumption) | (intros; apply _root_.BoundedBelowSequence <;> assumption)) := rfl
#print axioms recovered_2
abbrev BoundedBelowSequence (x : RealSequence) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, B ≤ x n

                                                  

def recovered_3 (x : RealSequence) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, x n ≤ B

                                                                   

example : @recovered_3 = (by first | exact @_root_.BoundedAboveSequence | (apply _root_.BoundedAboveSequence <;> assumption) | (intros; apply _root_.BoundedAboveSequence <;> assumption)) := rfl
#print axioms recovered_3
abbrev BoundedAboveSequence (x : RealSequence) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, x n ≤ B

                                                                   

lemma recovered_4 (x B : ℝ) :
    x ∈ closedBall (0 : ℝ) B ↔ |x| ≤ B := by
  simp
#print axioms recovered_4
alias «real_mem_closedBall_0_iff_abs_le» := recovered_4

lemma recovered_5 (x : ℕ → ℝ) (B : ℝ) :
    Set.range x ⊆ closedBall (0 : ℝ) B ↔ ∀ n, |x n| ≤ B := by
  constructor
  · intro h n
    have : x n ∈ closedBall (0 : ℝ) B := h ⟨n, rfl⟩
    exact (real_mem_closedBall_0_iff_abs_le (x n) B).1 this
  · intro h y hy
    rcases hy with ⟨n, rfl⟩
    exact (real_mem_closedBall_0_iff_abs_le (x n) B).2 (h n)
#print axioms recovered_5
alias «range_subset_closedBall_iff_abs_bound» := recovered_5

lemma recovered_6 (x : RealSequence) :
    BoundedSequence x ↔ Bornology.IsBounded (Set.range x) := by
  constructor
  · rintro ⟨B, hB⟩
    refine (isBounded_iff_subset_closedBall (s := Set.range x) (c := (0 : ℝ))).2 ?_
    refine ⟨B, ?_⟩
    exact (range_subset_closedBall_iff_abs_bound (x := x) (B := B)).2 hB
  · intro h
    rcases (isBounded_iff_subset_closedBall (s := Set.range x) (c := (0 : ℝ))).1 h with ⟨B, hB⟩
    refine ⟨B, ?_⟩
    exact (range_subset_closedBall_iff_abs_bound (x := x) (B := B)).1 hB
#print axioms recovered_6
alias «boundedSequence_iff_isBounded_range» := recovered_6

lemma recovered_7 (x : RealSequence) :
    BoundedAboveSequence x ↔ BddAbove (Set.range x) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rintro y ⟨n, rfl⟩
    exact hB n
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    intro n
    exact hB ⟨n, rfl⟩
#print axioms recovered_7
alias «boundedAboveSequence_iff_bddAbove_range» := recovered_7

lemma recovered_8 (x : RealSequence) :
    BoundedBelowSequence x ↔ BddBelow (Set.range x) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rintro y ⟨n, rfl⟩
    exact hB n
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    intro n
    exact hB ⟨n, rfl⟩
#print axioms recovered_8
alias «boundedBelowSequence_iff_bddBelow_range» := recovered_8

def recovered_9 (x : RealSequence) (l : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, |x n - l| < ε

                                                                               

example : @recovered_9 = (by first | exact @_root_.ConvergesTo | (apply _root_.ConvergesTo <;> assumption) | (intros; apply _root_.ConvergesTo <;> assumption)) := rfl
#print axioms recovered_9
abbrev ConvergesTo (x : RealSequence) (l : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, |x n - l| < ε

                                                                               

def recovered_10 (x : RealSequence) : Prop :=
  ∃ l : ℝ, ConvergesTo x l

                                                                       
                                           

example : @recovered_10 = (by first | exact @_root_.ConvergentSequence | (apply _root_.ConvergentSequence <;> assumption) | (intros; apply _root_.ConvergentSequence <;> assumption)) := rfl
#print axioms recovered_10
abbrev ConvergentSequence (x : RealSequence) : Prop :=
  ∃ l : ℝ, ConvergesTo x l

                                                                       
                                           

lemma recovered_11 (x : RealSequence) (l : ℝ) :
    ConvergesTo x l ↔ Filter.Tendsto x Filter.atTop (nhds l) := by
  unfold ConvergesTo
  simpa [Real.dist_eq] using (Metric.tendsto_atTop (u := x) (a := l)).symm
#print axioms recovered_11
alias «convergesTo_iff_tendsto» := recovered_11

lemma recovered_12 (a : ℝ) :
    ConvergesTo (fun _ : ℕ => a) a := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro n hn
  simpa using hε
#print axioms recovered_12
alias «constant_seq_converges» := recovered_12

lemma recovered_13 : ConvergesTo (fun _ : ℕ => (1 : ℝ)) 1 := by
  simpa using (constant_seq_converges (1 : ℝ))
#print axioms recovered_13
alias «constant_one_converges» := recovered_13

lemma recovered_14 :
    Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) Filter.atTop (nhds 0) := by
                                    
  simpa [Nat.cast_add, Nat.cast_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
#print axioms recovered_14
alias «tendsto_inv_nat_succ» := recovered_14

lemma recovered_15 :
    ConvergesTo (fun n : ℕ => (1 : ℝ) / (n + 1)) 0 := by
                                                                         
  simpa using (convergesTo_iff_tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) 0).2
    tendsto_inv_nat_succ
#print axioms recovered_15
alias «inv_nat_converges_to_zero» := recovered_15

lemma recovered_16 :
    ¬ ConvergentSequence (fun n : ℕ => (-1 : ℝ) ^ n) := by
  intro hconv
  rcases hconv with ⟨l, hl⟩
  rcases hl (1 / 2) (by norm_num) with ⟨M, hM⟩
  have h_even := hM (2 * M) (by nlinarith)
  have h_odd := hM (2 * M + 1) (by nlinarith)
  have h1 : |1 - l| < (1 / 2 : ℝ) := by
    simpa [pow_mul] using h_even
  have h2 : |-1 - l| < (1 / 2 : ℝ) := by
    simpa [pow_succ, pow_mul] using h_odd
  have hsum : (2 : ℝ) ≤ |1 - l| + |-1 - l| := by
    have hadd : |(1 - l) + (1 + l)| ≤ |1 - l| + |1 + l| := by
      simpa using (abs_add_le (1 - l) (1 + l))
    have hsum_eq : |(1 - l) + (1 + l)| = (2 : ℝ) := by
      have hinner : (1 - l) + (1 + l) = (2 : ℝ) := by ring
      have hstep : |(1 - l) + (1 + l)| = |(2 : ℝ)| := by
        simp [hinner]
      have habs : |(2 : ℝ)| = (2 : ℝ) := by norm_num
      exact hstep.trans habs
    have hrewrite : |1 + l| = |-1 - l| := by
      have hinner : -(1 + l) = -1 - l := by ring
      calc
        |1 + l| = |-(1 + l)| := by
          simpa using (abs_neg (1 + l)).symm
        _ = |-1 - l| := by
          simp [hinner]
    have : (2 : ℝ) ≤ |1 - l| + |1 + l| := by linarith
    simpa [hrewrite] using this
  have hlt : |1 - l| + |-1 - l| < (1 : ℝ) := by linarith
  linarith
#print axioms recovered_16
alias «alternating_signs_diverges» := recovered_16

lemma recovered_17 {x : RealSequence} {l l' : ℝ}
    (h₁ : ConvergesTo x l) (h₂ : ConvergesTo x l') : l = l' := by
  classical
  have hε : ∀ ε > 0, |l - l'| < ε := by
    intro ε hε
    rcases h₁ (ε / 2) (by linarith) with ⟨M₁, hM₁⟩
    rcases h₂ (ε / 2) (by linarith) with ⟨M₂, hM₂⟩
    let M := max M₁ M₂
    have hx1 : |x M - l| < ε / 2 := by
      dsimp [M] at *
      exact hM₁ M (Nat.le_max_left _ _)
    have hx2 : |x M - l'| < ε / 2 := by
      dsimp [M] at *
      exact hM₂ M (Nat.le_max_right _ _)
    have htriangle : |l - l'| ≤ |x M - l| + |x M - l'| := by
      have h := abs_sub_le l (x M) l'
      have hswap : |l - x M| = |x M - l| := by
        simpa using (abs_sub_comm l (x M))
      simpa [hswap] using h
    have hsum : |x M - l| + |x M - l'| < ε := by linarith
    exact lt_of_le_of_lt htriangle hsum
  by_contra hneq
  have hpos : |l - l'| > 0 := abs_pos.mpr (sub_ne_zero.mpr hneq)
  have hcontra := hε (|l - l'| / 2) (by linarith)
  linarith
#print axioms recovered_17
alias «convergesTo_unique» := recovered_17

lemma recovered_18 {x : RealSequence}
    (hx : ConvergentSequence x) : BoundedSequence x := by
  classical
  rcases hx with ⟨l, hl⟩
  rcases hl 1 (by norm_num) with ⟨M, hM⟩
                                                        
  let s : Finset ℝ := (Finset.range (M + 1)).image (fun n => |x n|)
  have hs_nonempty : s.Nonempty := by
    refine ⟨|x 0|, ?_⟩
    have h0 : 0 ∈ Finset.range (M + 1) := by simp
    exact Finset.mem_image.mpr ⟨0, h0, by simp⟩
  refine ⟨max (|l| + 1) (s.max' hs_nonempty), ?_⟩
  intro n
  by_cases hlt : n < M
  ·                                                         
    have hmem_range : n ∈ Finset.range (M + 1) :=
      Finset.mem_range.mpr (Nat.lt_trans hlt (Nat.lt_succ_self _))
    have hmem : |x n| ∈ s := by
      refine Finset.mem_image.mpr ?_
      exact ⟨n, hmem_range, rfl⟩
    have hmax' : |x n| ≤ s.max' ⟨|x n|, hmem⟩ :=
      Finset.le_max' (s := s) (x := |x n|) hmem
    have hmax : |x n| ≤ s.max' hs_nonempty := by
      simpa using hmax'
    exact le_trans hmax (le_max_right _ _)
  ·                                    
    have hge : n ≥ M := Nat.le_of_not_lt hlt
    have hlt1 : |x n - l| < 1 := hM n hge
    have htriangle : |x n| ≤ |x n - l| + |l| := by
                                                      
      simpa using (abs_sub_le (x n) l 0)
    have hbound : |x n| ≤ |l| + 1 := by
      have hsum : |x n - l| + |l| < |l| + 1 := by linarith
      have hlt' : |x n| < |l| + 1 := lt_of_le_of_lt htriangle hsum
      exact le_of_lt hlt'
    exact le_trans hbound (le_max_left _ _)
#print axioms recovered_18
alias «convergentSequence_bounded» := recovered_18

lemma recovered_19 (n : ℕ) :
    |((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1| =
      (n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) := by
  have hpos : 0 < ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) := by
    have hpos' : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hnonneg : 0 ≤ (n + 1 : ℝ) ^ 2 := sq_nonneg _
    exact add_pos_of_nonneg_of_pos hnonneg hpos'
  have hden_ne : ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) ≠ 0 := ne_of_gt hpos
  have hrewrite :
      ((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1 =
        -((n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ))) := by
    have hnum :
        ((n + 1 : ℝ) ^ 2 + 1) - ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) =
          -(n : ℝ) := by ring
    calc
      ((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1
          = (((n + 1 : ℝ) ^ 2 + 1) - ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ))) /
              ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) := by
              field_simp [hden_ne]
      _ = -(n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) := by simp [hnum]
      _ = -((n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ))) := by ring
  have hnonneg :
      0 ≤ (n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) :=
    div_nonneg (by exact_mod_cast Nat.zero_le n) hpos.le
  calc
    |((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1|
        = |-((n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)))| := by
            simp [hrewrite]
    _ = (n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) := by
      simp [abs_of_nonneg hnonneg]
#print axioms recovered_19
alias «quadratic_fraction_abs_sub_eq» := recovered_19

lemma recovered_20 (n : ℕ) :
    |((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1| ≤
      (1 : ℝ) / (n + 1) := by
  have hpos1 : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hpos2 : 0 < (n + 2 : ℝ) := by nlinarith
  have hpos_mul : 0 < (n + 1 : ℝ) * (n + 2) := mul_pos hpos1 hpos2
  have hden_eq :
      ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) = (n + 1 : ℝ) * (n + 2) := by ring
  have hbound :
      (n : ℝ) / ((n + 1 : ℝ) * (n + 2)) ≤ (1 : ℝ) / (n + 1) := by
    have hnonzero1 : (n + 1 : ℝ) ≠ 0 := by nlinarith
    have hnonzero2 : (n + 2 : ℝ) ≠ 0 := by nlinarith
    field_simp [hnonzero1, hnonzero2]
    nlinarith
  calc
    |((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1|
        = (n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) :=
      quadratic_fraction_abs_sub_eq n
    _ = (n : ℝ) / ((n + 1 : ℝ) * (n + 2)) := by simp [hden_eq]
    _ ≤ (1 : ℝ) / (n + 1) := hbound
#print axioms recovered_20
alias «quadratic_fraction_abs_le_inv» := recovered_20

lemma recovered_21 :
    ConvergesTo
      (fun n : ℕ =>
        ((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ))) 1 := by
  intro ε hε
  rcases inv_nat_converges_to_zero ε hε with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n hn
  have hnonneg : 0 ≤ (1 : ℝ) / (n + 1) := by
    have hpos : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact div_nonneg (by norm_num) hpos.le
  have hM' : (1 : ℝ) / (n + 1) < ε := by
    have hbound : |(n + 1 : ℝ)⁻¹| < ε := by
      simpa [one_div] using hM n hn
    have hpos_inv : 0 ≤ (n + 1 : ℝ)⁻¹ := by
      have hpos : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact inv_nonneg.mpr hpos.le
    have hbound' : (n + 1 : ℝ)⁻¹ < ε := by
      have habs : |(n + 1 : ℝ)⁻¹| = (n + 1 : ℝ)⁻¹ := abs_of_nonneg hpos_inv
      simpa [habs] using hbound
    simpa [one_div] using hbound'
  have hbound := quadratic_fraction_abs_le_inv n
  exact lt_of_le_of_lt hbound hM'
#print axioms recovered_21
alias «quadratic_fraction_converges_to_one» := recovered_21

def recovered_22 (x : RealSequence) : Prop :=
  ∀ n : ℕ, x n ≤ x (n + 1)

                                                           

example : @recovered_22 = (by first | exact @_root_.MonotoneIncreasingSequence | (apply _root_.MonotoneIncreasingSequence <;> assumption) | (intros; apply _root_.MonotoneIncreasingSequence <;> assumption)) := rfl
#print axioms recovered_22
abbrev MonotoneIncreasingSequence (x : RealSequence) : Prop :=
  ∀ n : ℕ, x n ≤ x (n + 1)

                                                           

def recovered_23 (x : RealSequence) : Prop :=
  ∀ n : ℕ, x n ≥ x (n + 1)

                                                               

example : @recovered_23 = (by first | exact @_root_.MonotoneDecreasingSequence | (apply _root_.MonotoneDecreasingSequence <;> assumption) | (intros; apply _root_.MonotoneDecreasingSequence <;> assumption)) := rfl
#print axioms recovered_23
abbrev MonotoneDecreasingSequence (x : RealSequence) : Prop :=
  ∀ n : ℕ, x n ≥ x (n + 1)

                                                               

def recovered_24 (x : RealSequence) : Prop :=
  MonotoneIncreasingSequence x ∨ MonotoneDecreasingSequence x

                                                                            
             

example : @recovered_24 = (by first | exact @_root_.MonotoneSequence | (apply _root_.MonotoneSequence <;> assumption) | (intros; apply _root_.MonotoneSequence <;> assumption)) := rfl
#print axioms recovered_24
abbrev MonotoneSequence (x : RealSequence) : Prop :=
  MonotoneIncreasingSequence x ∨ MonotoneDecreasingSequence x

                                                                            
             

theorem recovered_25 {x : RealSequence}
    (hx : MonotoneIncreasingSequence x) (hB : BoundedSequence x) :
    ConvergesTo x (sSup (Set.range x)) := by
  classical
  let S : Set ℝ := Set.range x
  have hne : S.Nonempty := ⟨x 0, ⟨0, rfl⟩⟩
  obtain ⟨B, hBabs⟩ := hB
  have hBddAbove : BddAbove S := by
    refine ⟨B, ?_⟩
    intro y hy
    rcases hy with ⟨n, rfl⟩
    have hle : x n ≤ |x n| := le_abs_self _
    exact hle.trans (hBabs n)
  have hLub : IsLUB S (sSup S) := Real.isLUB_sSup hne hBddAbove
  have hUpper : ∀ n, x n ≤ sSup S := fun n => hLub.1 ⟨n, rfl⟩
  have hmono : Monotone x := monotone_nat_of_le_succ hx
  intro ε hε
  have hεpos : 0 < ε := hε
  have hExist : ∃ M : ℕ, sSup S - ε < x M := by
    classical
    by_contra hcontra
    have hupperBound : sSup S - ε ∈ upperBounds S := by
      intro y hy
      rcases hy with ⟨n, rfl⟩
      have hxle : ¬ sSup S - ε < x n := (not_exists.mp hcontra) n
      exact le_of_not_gt hxle
    have hle : sSup S ≤ sSup S - ε := hLub.2 hupperBound
    have hneg : ε ≤ 0 := by linarith
    exact (not_lt_of_ge hneg) hεpos
  rcases hExist with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n hn
  have hx_ge : x M ≤ x n := hmono hn
  have hgt : sSup S - ε < x n := lt_of_lt_of_le hM hx_ge
  have hleSup : x n ≤ sSup S := hUpper n
  have hdist : |x n - sSup S| = sSup S - x n := by
    have hnonpos : x n - sSup S ≤ 0 := sub_nonpos.mpr hleSup
    calc
      |x n - sSup S| = -(x n - sSup S) := by simpa using (abs_of_nonpos hnonpos)
      _ = sSup S - x n := by ring
  have hlt : sSup S - x n < ε := by linarith
  have : |x n - sSup S| < ε := by simpa [hdist] using hlt
  simpa [S] using this
#print axioms recovered_25
alias «monotoneIncreasingSequence_tendsto_sup» := recovered_25

theorem recovered_26 {x : RealSequence}
    (hx : MonotoneDecreasingSequence x) (hB : BoundedSequence x) :
    ConvergesTo x (sInf (Set.range x)) := by
  classical
  let S : Set ℝ := Set.range x
  have hne : S.Nonempty := ⟨x 0, ⟨0, rfl⟩⟩
  obtain ⟨B, hBabs⟩ := hB
  have hBddBelow : BddBelow S := by
    refine ⟨-B, ?_⟩
    intro y hy
    rcases hy with ⟨n, rfl⟩
    have hpair := abs_le.mp (hBabs n)
    exact hpair.1
  have hGlb : IsGLB S (sInf S) := Real.isGLB_sInf hne hBddBelow
  have hLower : ∀ n, sInf S ≤ x n := fun n => hGlb.1 ⟨n, rfl⟩
  have hmono : Antitone x := antitone_nat_of_succ_le (by
    intro n
    simpa using hx n)
  intro ε hε
  have hεpos : 0 < ε := hε
  have hExist : ∃ M : ℕ, x M < sInf S + ε := by
    classical
    by_contra hcontra
    have hlowerBound : sInf S + ε ∈ lowerBounds S := by
      intro y hy
      rcases hy with ⟨n, rfl⟩
      have hxge : ¬ x n < sInf S + ε := (not_exists.mp hcontra) n
      exact le_of_not_gt hxge
    have hle : sInf S + ε ≤ sInf S := hGlb.2 hlowerBound
    have hneg : ε ≤ 0 := by linarith
    exact (not_lt_of_ge hneg) hεpos
  rcases hExist with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n hn
  have hx_le : x n ≤ x M := hmono hn
  have hlt : x n < sInf S + ε := lt_of_le_of_lt hx_le hM
  have hge : sInf S ≤ x n := hLower n
  have hdist : |x n - sInf S| = x n - sInf S := by
    have hnonneg : 0 ≤ x n - sInf S := sub_nonneg.mpr hge
    simpa using (abs_of_nonneg hnonneg)
  have hlt' : x n - sInf S < ε := by linarith
  have : |x n - sInf S| < ε := by simpa [hdist] using hlt'
  simpa [S] using this
#print axioms recovered_26
alias «monotoneDecreasingSequence_tendsto_inf» := recovered_26

theorem recovered_27 {x : RealSequence}
    (hx : MonotoneSequence x) :
    BoundedSequence x ↔ ConvergentSequence x := by
  constructor
  · intro hB
    rcases hx with hinc | hdec
    · refine ⟨sSup (Set.range x), ?_⟩
      exact monotoneIncreasingSequence_tendsto_sup hinc hB
    · refine ⟨sInf (Set.range x), ?_⟩
      exact monotoneDecreasingSequence_tendsto_inf hdec hB
  · intro hconv
    exact convergentSequence_bounded hconv
#print axioms recovered_27
alias «monotone_sequence_bounded_iff_convergent» := recovered_27

lemma recovered_28 (x : RealSequence) :
    MonotoneIncreasingSequence x ↔ Monotone x := by
  constructor
  · intro hx
    exact monotone_nat_of_le_succ hx
  · intro hmono n
    exact hmono (Nat.le_succ n)
#print axioms recovered_28
alias «monotoneIncreasingSequence_iff_monotone» := recovered_28

lemma recovered_29 (x : RealSequence) :
    MonotoneDecreasingSequence x ↔ Antitone x := by
  constructor
  · intro hx
    refine antitone_nat_of_succ_le ?_
    intro n
    simpa using hx n
  · intro hanti n
    simpa using hanti (Nat.le_succ n)
#print axioms recovered_29
alias «monotoneDecreasingSequence_iff_antitone» := recovered_29

lemma recovered_30 :
    MonotoneDecreasingSequence (fun n : ℕ => (1 : ℝ) / Real.sqrt (n + 1)) ∧
      BoundedBelowSequence (fun n : ℕ => (1 : ℝ) / Real.sqrt (n + 1)) ∧
        ConvergesTo (fun n : ℕ => (1 : ℝ) / Real.sqrt (n + 1)) 0 := by
  classical
  set x : RealSequence := fun n : ℕ => (1 : ℝ) / Real.sqrt (n + 1)
  have hx_mono : MonotoneDecreasingSequence x := by
    intro n
    have hle : (n + 1 : ℝ) ≤ n + (1 + 1) := by nlinarith
    have hsqrt : Real.sqrt (n + 1) ≤ Real.sqrt (n + (1 + 1)) :=
      Real.sqrt_le_sqrt hle
    have hpos : 0 < Real.sqrt (n + 1) := by
      have hpos' : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact Real.sqrt_pos.2 hpos'
    have hdiv := one_div_le_one_div_of_le hpos hsqrt
                                                                
    simpa [x, Nat.succ_eq_add_one, add_assoc, add_left_comm, add_comm] using hdiv
  have hx_nonneg : ∀ n, 0 ≤ x n := by
    intro n
    dsimp [x]
    have hnonneg : 0 ≤ Real.sqrt (n + 1) := Real.sqrt_nonneg _
    have hpos : 0 ≤ (1 : ℝ) := by norm_num
    exact div_nonneg hpos hnonneg
  have hx_lower : BoundedBelowSequence x := by
    refine ⟨0, ?_⟩
    intro n
    simpa using hx_nonneg n
  have hx_antitone : Antitone x :=
    (monotoneDecreasingSequence_iff_antitone x).1 hx_mono
  have hx_bdd : BoundedSequence x := by
    refine ⟨1, ?_⟩
    intro n
    have hle : x n ≤ x 0 := hx_antitone (Nat.zero_le n)
    have hnonneg := hx_nonneg n
    calc
      |x n| = x n := abs_of_nonneg hnonneg
      _ ≤ x 0 := hle
      _ = (1 : ℝ) := by dsimp [x]; norm_num
  have hconv_inf : ConvergesTo x (sInf (Set.range x)) :=
    monotoneDecreasingSequence_tendsto_inf hx_mono hx_bdd
                              
  have hne : (Set.range x).Nonempty := ⟨x 0, ⟨0, rfl⟩⟩
  have hbddBelow : BddBelow (Set.range x) := by
    refine ⟨0, ?_⟩
    intro y hy
    rcases hy with ⟨n, rfl⟩
    simpa using hx_nonneg n
  have hInf := Real.isGLB_sInf hne hbddBelow
  have hLower : 0 ∈ lowerBounds (Set.range x) := by
    intro y hy
    rcases hy with ⟨n, rfl⟩
    exact hx_nonneg n
  have hge : 0 ≤ sInf (Set.range x) := hInf.2 hLower
                                                                                
  have hsmall : ∀ ε > 0, ∃ n : ℕ, x n < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
    have hposεsq : 0 < ε ^ 2 := by nlinarith
    have hpos_div : 0 < (1 / ε ^ 2 : ℝ) := by
      have hpos : 0 < ε ^ 2 := by nlinarith
      have h := inv_pos.mpr hpos
      simpa [one_div] using h
    have hN' : (1 / ε ^ 2 : ℝ) < N + 1 := by
      have hNreal : (1 / ε ^ 2 : ℝ) < N := by exact_mod_cast hN
      linarith
    have hposN1 : 0 < (N + 1 : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hdiv_lt : (1 : ℝ) / (N + 1) < ε ^ 2 := by
      have h := one_div_lt_one_div_of_lt hpos_div hN'
      have hne : (ε ^ 2 : ℝ) ≠ 0 := by nlinarith
      have hrewrite : (1 : ℝ) / (1 / ε ^ 2) = ε ^ 2 := by
        field_simp [hne]
      simpa [hrewrite] using h
    have hxN_sq : (x N) ^ 2 = (1 : ℝ) / (N + 1 : ℝ) := by
      dsimp [x]
      have hnonneg : 0 ≤ (N + 1 : ℝ) := by nlinarith
      have hsqrt_sq : (Real.sqrt (N + 1)) ^ 2 = (N + 1 : ℝ) := by
        simpa using (Real.sq_sqrt hnonneg)
      calc
        ((1 : ℝ) / Real.sqrt (N + 1)) ^ 2
            = (1 : ℝ) ^ 2 / (Real.sqrt (N + 1)) ^ 2 := by
                exact div_pow (1 : ℝ) (Real.sqrt (N + 1)) 2
        _ = (1 : ℝ) / (N + 1 : ℝ) := by
              simp [hsqrt_sq]
    have hsq_lt : (x N) ^ 2 < ε ^ 2 := by simpa [hxN_sq] using hdiv_lt
    have hxN_nonneg := hx_nonneg N
    have hxN_lt : x N < ε := by
      have habs_lt : |x N| < |ε| := (sq_lt_sq).1 hsq_lt
      have hxN_abs : |x N| = x N := abs_of_nonneg hxN_nonneg
      have hε_abs : |ε| = ε := abs_of_nonneg hε.le
      simpa [hxN_abs, hε_abs] using habs_lt
    exact ⟨N, hxN_lt⟩
  have hle : sInf (Set.range x) ≤ 0 := by
    by_contra hpos
    have hεpos : 0 < sInf (Set.range x) / 2 := by linarith
    rcases hsmall _ hεpos with ⟨n, hn⟩
    have hsInf_le : sInf (Set.range x) ≤ x n := (hInf.1) ⟨n, rfl⟩
    have hlt : sInf (Set.range x) < sInf (Set.range x) / 2 :=
      lt_of_le_of_lt hsInf_le hn
    linarith
  have hsInf_eq : sInf (Set.range x) = 0 := le_antisymm hle hge
  have hconv0 : ConvergesTo x 0 := by
    simpa [hsInf_eq] using hconv_inf
  refine ⟨?_, ?_, ?_⟩
  · simpa [x] using hx_mono
  · simpa [x] using hx_lower
  · simpa [x] using hconv0
#print axioms recovered_30
alias «inv_sqrt_sequence_converges» := recovered_30

lemma recovered_31 :
    MonotoneIncreasingSequence
        (fun n : ℕ =>
          Finset.sum (Finset.range (n + 1)) (fun k : ℕ => (1 : ℝ) / (k + 1))) ∧
      ¬ BoundedAboveSequence
        (fun n : ℕ =>
          Finset.sum (Finset.range (n + 1)) (fun k : ℕ => (1 : ℝ) / (k + 1))) := by
  classical
  set s : ℕ → ℝ :=
    fun n => Finset.sum (Finset.range (n + 1)) (fun k : ℕ => (1 : ℝ) / (k + 1))
  have hs_mono : MonotoneIncreasingSequence s := by
    intro n
    have hsucc :
        s (n + 1) = s n + (1 : ℝ) / (n + 2) := by
      have h :=
        (Finset.sum_range_succ (n := n + 1)
          (f := fun k : ℕ => (1 : ℝ) / (k + 1)))
                                         
      have hrewrite : (↑n + 1 + 1 : ℝ) = n + 2 := by ring
      simpa [s, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        one_div, hrewrite] using h
    have hpos : 0 ≤ (1 : ℝ) / (n + 2) := by
      have hpos' : 0 < (n + 2 : ℝ) := by exact_mod_cast Nat.succ_pos (n + 1)
      exact div_nonneg (by norm_num) hpos'.le
    have hle : s n ≤ s n + (1 : ℝ) / (n + 2) := by linarith
    simpa [hsucc] using hle
  refine ⟨?_, ?_⟩
  · simpa [s] using hs_mono
  · intro hB
    rcases hB with ⟨B, hB⟩
                                          
    let t : ℕ → ℝ :=
      fun n => Finset.sum (Finset.range n) (fun k : ℕ => (1 : ℝ) / (k + 1))
    have ht : Filter.Tendsto t Filter.atTop Filter.atTop :=
      Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hB1 := (Filter.tendsto_atTop.1 ht) (B + 1)
    rcases (Filter.eventually_atTop.1 hB1) with ⟨N, hN⟩
    have hge_t : B + 1 ≤ t N := hN N (le_rfl)
    have hsum_s :
        s N = t N + (1 : ℝ) / (N + 1) := by
      have h :=
        (Finset.sum_range_succ (n := N)
          (f := fun k : ℕ => (1 : ℝ) / (k + 1)))
      simpa [s, t, Nat.succ_eq_add_one, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
    have hpos : 0 ≤ (1 : ℝ) / (N + 1) := by
      have hpos' : 0 < (N + 1 : ℝ) := by exact_mod_cast Nat.succ_pos N
      exact div_nonneg (by norm_num) hpos'.le
    have hge_s : B + 1 ≤ s N := by
      have hle : t N ≤ s N := by linarith [hsum_s]
      exact le_trans hge_t hle
    have hcontr := hB N
    linarith
#print axioms recovered_31
alias «harmonic_partial_sums_unbounded» := recovered_31

lemma recovered_32 {S : Set ℝ}
    (hS : S.Nonempty) (hbounded : Bornology.IsBounded S) :
    ∃ x y : RealSequence,
      (∀ n : ℕ, x n ∈ S) ∧ (∀ n : ℕ, y n ∈ S) ∧
        MonotoneIncreasingSequence x ∧ MonotoneDecreasingSequence y ∧
          ConvergesTo x (sSup S) ∧ ConvergesTo y (sInf S) := by
  classical
  have hBddAbove : BddAbove S := hbounded.bddAbove
  have hBddBelow : BddBelow S := hbounded.bddBelow
  rcases exists_seq_tendsto_sSup (α := ℝ) hS hBddAbove with ⟨x, hx_mono, hx_tendsto, hx_mem⟩
  rcases exists_seq_tendsto_sInf (α := ℝ) hS hBddBelow with ⟨y, hy_anti, hy_tendsto, hy_mem⟩
  refine ⟨x, y, hx_mem, hy_mem, ?_, ?_, ?_, ?_⟩
  · exact (monotoneIncreasingSequence_iff_monotone x).2 hx_mono
  · exact (monotoneDecreasingSequence_iff_antitone y).2 hy_anti
  · exact (convergesTo_iff_tendsto x (sSup S)).2 hx_tendsto
  · exact (convergesTo_iff_tendsto y (sInf S)).2 hy_tendsto
#print axioms recovered_32
alias «exists_monotone_sequences_tendsto_sup_inf» := recovered_32

def recovered_33 (x : RealSequence) (K : ℕ) : RealSequence :=
  fun n : ℕ => x (n + (K + 1))

                                                                         
                                         

example : @recovered_33 = (by first | exact @_root_.sequenceTail | (apply _root_.sequenceTail <;> assumption) | (intros; apply _root_.sequenceTail <;> assumption)) := rfl
#print axioms recovered_33
abbrev sequenceTail (x : RealSequence) (K : ℕ) : RealSequence :=
  fun n : ℕ => x (n + (K + 1))

                                                                         
                                         

lemma recovered_34 {x : RealSequence} {l : ℝ} (K : ℕ)
    (hx : ConvergesTo x l) : ConvergesTo (sequenceTail x K) l := by
  intro ε hε
  rcases hx ε hε with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n hn
  have hle : n ≤ n + (K + 1) := Nat.le_add_right _ _
  have hge : M ≤ n + (K + 1) := le_trans hn hle
  have h := hM (n + (K + 1)) hge
  simpa [sequenceTail] using h
#print axioms recovered_34
alias «convergesTo_tail_of_converges» := recovered_34

lemma recovered_35 {x : RealSequence} {l : ℝ} (K : ℕ)
    (hK : ConvergesTo (sequenceTail x K) l) : ConvergesTo x l := by
  intro ε hε
  rcases hK ε hε with ⟨M', hM'⟩
  refine ⟨M' + (K + 1), ?_⟩
  intro n hn
  have hKle : K + 1 ≤ n := le_trans (Nat.le_add_left _ _) hn
  have htail : M' ≤ n - (K + 1) := (Nat.le_sub_iff_add_le hKle).2 hn
  have h := hM' (n - (K + 1)) htail
  have hrewrite : n - (K + 1) + (K + 1) = n := Nat.sub_add_cancel hKle
  simpa [sequenceTail, hrewrite] using h
#print axioms recovered_35
alias «convergesTo_of_tail_converges» := recovered_35

lemma recovered_36 (x : RealSequence) :
    ConvergentSequence x ↔
      ∀ K : ℕ, ConvergentSequence (sequenceTail x K) := by
  constructor
  · rintro ⟨l, hl⟩ K
    exact ⟨l, convergesTo_tail_of_converges K hl⟩
  · intro h
    have h0 := h 0
    rcases h0 with ⟨l, hl⟩
    exact ⟨l, convergesTo_of_tail_converges 0 hl⟩
#print axioms recovered_36
alias «convergentSequence_iff_all_tails_converge» := recovered_36

lemma recovered_37 (x : RealSequence) :
    ConvergentSequence x ↔ ∃ K : ℕ, ConvergentSequence (sequenceTail x K) := by
  constructor
  · intro hx
    rcases hx with ⟨l, hl⟩
    exact ⟨0, ⟨l, convergesTo_tail_of_converges 0 hl⟩⟩
  · rintro ⟨K, hK⟩
    rcases hK with ⟨l, hl⟩
    exact ⟨l, convergesTo_of_tail_converges K hl⟩
#print axioms recovered_37
alias «convergentSequence_iff_exists_tail_converges» := recovered_37

lemma recovered_38 {x : RealSequence} {l l' : ℝ} (K : ℕ)
    (hx : ConvergesTo x l) (hK : ConvergesTo (sequenceTail x K) l') :
    l = l' := by
  have htail := convergesTo_tail_of_converges K hx
  exact convergesTo_unique htail hK
#print axioms recovered_38
alias «convergesTo_tail_limit_eq» := recovered_38

structure recovered_structure_39 (x : RealSequence) where
                                                                            
                      
  indices : ℕ → ℕ
  strictlyIncreasing : StrictMono indices

                                                                    
                         

def recovered_structure_equivalence_39 (x : RealSequence) : recovered_structure_39 (x := x) ≃ (_root_.RealSubsequence x) := { toFun := fun s => ⟨s.indices, s.strictlyIncreasing⟩, invFun := fun s => ⟨s.indices, s.strictlyIncreasing⟩, left_inv := by intro s; cases s; rfl, right_inv := by intro s; cases s; rfl }
#print axioms recovered_structure_equivalence_39
abbrev RealSubsequence := @recovered_structure_39

lemma recovered_40 {x : RealSequence} (s : RealSubsequence x) :
    ∀ i, i ≤ s.indices i := by
  intro i
  induction' i with i ih
  · exact Nat.zero_le _
  · have hlt : s.indices i < s.indices i.succ :=
      s.strictlyIncreasing (Nat.lt_succ_self i)
    have hle_succ : (s.indices i).succ ≤ s.indices i.succ :=
      Nat.succ_le_of_lt hlt
    have hle_step : i.succ ≤ (s.indices i).succ := Nat.succ_le_succ ih
    exact le_trans hle_step hle_succ
#print axioms recovered_40
alias «subsequence_indices_ge_self» := recovered_40

def RealSubsequence.recovered_41 {x : RealSequence} (s : RealSubsequence x) :
    RealSequence :=
  fun i : ℕ => x (s.indices i)

                                                                             
                                        

theorem recovered_owner_equation_41 {x : RealSequence} (s : RealSubsequence x) : RealSubsequence.recovered_41 (x := x) (s := s) = (_root_.RealSubsequence.asSequence (recovered_structure_equivalence_39 x s)) := by rfl
#print axioms recovered_owner_equation_41
#print axioms RealSubsequence.recovered_41
abbrev RealSubsequence.asSequence {x : RealSequence} (s : RealSubsequence x) :
    RealSequence :=
  fun i : ℕ => x (s.indices i)

                                                                             
                                        

def recovered_42 (x y : RealSequence) : Prop :=
  ∃ s : RealSubsequence x, y = s.asSequence

                                                                        
                                                                         
                                                                           

theorem recovered_owner_equation_42 (x y : RealSequence) : recovered_42 (x := x) (y := y) = (_root_.IsRealSubsequence x y) := by
  apply propext
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨recovered_structure_equivalence_39 x s, hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨(recovered_structure_equivalence_39 x).symm s, hs⟩
#print axioms recovered_owner_equation_42
#print axioms recovered_42
abbrev IsRealSubsequence (x y : RealSequence) : Prop :=
  ∃ s : RealSubsequence x, y = s.asSequence

                                                                        
                                                                         
                                                                           

lemma recovered_43 {x : RealSequence} {l : ℝ}
    (hx : ConvergesTo x l) (s : RealSubsequence x) :
    ConvergesTo (s.asSequence) l := by
  intro ε hε
  rcases hx ε hε with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro i hi
  have hindex : i ≤ s.indices i := subsequence_indices_ge_self (x := x) s i
  have hMi : M ≤ s.indices i := le_trans hi hindex
  have h := hM (s.indices i) hMi
  simpa [RealSubsequence.asSequence] using h
#print axioms recovered_43
alias «convergesTo_subsequence» := recovered_43

def recovered_44 : RealSequence :=
  fun n : ℕ => if n % 2 = 0 then (1 : ℝ) else 0

                                                                                
                                                             

example : @recovered_44 = (by first | exact @_root_.alternatingZeroOneSequence | (apply _root_.alternatingZeroOneSequence <;> assumption) | (intros; apply _root_.alternatingZeroOneSequence <;> assumption)) := rfl
#print axioms recovered_44
abbrev alternatingZeroOneSequence : RealSequence :=
  fun n : ℕ => if n % 2 = 0 then (1 : ℝ) else 0

                                                                                
                                                             

lemma recovered_45 :
    ¬ ConvergentSequence alternatingZeroOneSequence ∧
      ConvergesTo (fun i : ℕ => alternatingZeroOneSequence (2 * i)) 1 ∧
      ConvergesTo (fun i : ℕ => alternatingZeroOneSequence (2 * i + 1)) 0 := by
                                               
  have h_even_eval : ∀ i : ℕ, alternatingZeroOneSequence (2 * i) = 1 := by
    intro i
    simp [alternatingZeroOneSequence]
  have h_odd_eval : ∀ i : ℕ, alternatingZeroOneSequence (2 * i + 1) = 0 := by
    intro i
    simp [alternatingZeroOneSequence, Nat.add_mod]
                                           
  have h_even_const :
      (fun i : ℕ => alternatingZeroOneSequence (2 * i)) =
        fun _ : ℕ => (1 : ℝ) := by
    funext i
    simpa using h_even_eval i
                                          
  have h_odd_const :
      (fun i : ℕ => alternatingZeroOneSequence (2 * i + 1)) =
        fun _ : ℕ => (0 : ℝ) := by
    funext i
    simpa using h_odd_eval i
                                          
  have h_even_conv :
      ConvergesTo (fun i : ℕ => alternatingZeroOneSequence (2 * i)) 1 := by
    simpa [h_even_const] using (constant_seq_converges (1 : ℝ))
                                         
  have h_odd_conv :
      ConvergesTo (fun i : ℕ => alternatingZeroOneSequence (2 * i + 1)) 0 := by
    simpa [h_odd_const] using (constant_seq_converges (0 : ℝ))
                                      
  have h_not_conv : ¬ ConvergentSequence alternatingZeroOneSequence := by
    intro hconv
    rcases hconv with ⟨l, hl⟩
    rcases hl (1 / 2) (by norm_num) with ⟨M, hM⟩
    have h_even := hM (2 * M) (by nlinarith)
    have h_odd := hM (2 * M + 1) (by nlinarith)
    have h1 : |1 - l| < (1 / 2 : ℝ) := by
      simpa [h_even_eval] using h_even
    have h0 : |l| < (1 / 2 : ℝ) := by
      have h0' : |0 - l| < (1 / 2 : ℝ) := by
        simpa [h_odd_eval] using h_odd
      simpa [sub_eq_add_neg] using h0'
    have htriangle : (1 : ℝ) ≤ |1 - l| + |l| := by
      have h := abs_sub_le (1 : ℝ) l 0
                                      
      simpa using h
    have hcontr : False := by linarith
    exact hcontr.elim
  exact ⟨h_not_conv, h_even_conv, h_odd_conv⟩
#print axioms recovered_45
alias «alternatingZeroOne_subsequences_converge» := recovered_45
end Section01
end Chap02



end Recovery_F_ac3b0532907311266ce33351
