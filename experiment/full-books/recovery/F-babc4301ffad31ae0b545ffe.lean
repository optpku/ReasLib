import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap06.section01
import ReasLib.Analysis.Normed.SupNormOn
import ReasLib.Analysis.SpecialFunctions.Trigonometric
import ReasLib.Analysis.SpecificLimits.FunctionSequences
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_babc4301ffad31ae0b545ffe

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



section Chap06
section Section01

universe u

open Filter
open scoped Topology
open scoped BigOperators

                                                                              
                                                                          
                                                                            
                               

def recovered_0 {S : Type u} (f : ℕ → S → ℝ) (g : S → ℝ) : Prop :=
  ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))

                                                                     
                                                                           
                                                                 

example : @recovered_0 = (by first | exact @_root_.pointwiseConverges | (apply _root_.pointwiseConverges <;> assumption) | (intros; apply _root_.pointwiseConverges <;> assumption)) := rfl
#print axioms recovered_0
abbrev pointwiseConverges {S : Type u} (f : ℕ → S → ℝ) (g : S → ℝ) : Prop :=
  ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))

                                                                     
                                                                           
                                                                 

theorem recovered_1 {S : Type u} (f : ℕ → S → ℝ)
    (g : S → ℝ) :
    pointwiseConverges f g ↔
      ∀ x : S, ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, |f n x - g x| < ε := by
  first
  | exact _root_.pointwiseConverges_iff_abs_sub_lt
  | exact _root_.pointwiseConverges_iff_abs_sub_lt (S := S) (f := f) (g := g)
  | solve | apply _root_.pointwiseConverges_iff_abs_sub_lt <;> assumption
  | solve | symm; apply _root_.pointwiseConverges_iff_abs_sub_lt <;> assumption

#print axioms recovered_1
alias «pointwiseConverges_iff_abs_sub_lt» := recovered_1

lemma recovered_2 :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Tendsto (fun n : ℕ => x ^ (2 * n)) atTop
        (𝓝 (if x = 1 ∨ x = -1 then (1 : ℝ) else 0)) := by
  first
  | exact _root_.Real.tendsto_pow_even_on_Icc_neg_one_one
  | solve | apply _root_.Real.tendsto_pow_even_on_Icc_neg_one_one <;> assumption
  | solve | symm; apply _root_.Real.tendsto_pow_even_on_Icc_neg_one_one <;> assumption

#print axioms recovered_2
alias «pointwiseConverges_pow_even» := recovered_2

lemma recovered_3 :
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      Tendsto (fun n : ℕ =>
        Finset.sum (Finset.range (n + 1)) (fun k => x ^ k)) atTop
        (𝓝 (1 / (1 - x))) := by
  first
  | exact _root_.tendsto_partialSums_geometric_of_abs_lt_one
  | solve | apply _root_.tendsto_partialSums_geometric_of_abs_lt_one <;> assumption
  | solve | symm; apply _root_.tendsto_partialSums_geometric_of_abs_lt_one <;> assumption

#print axioms recovered_3
alias «tendsto_partialSums_geometric_of_abs_lt_one» := recovered_3

lemma recovered_4 :
    Tendsto (fun n : ℕ => Real.sin ((n : ℝ) * 0)) atTop (𝓝 0) := by
  first
  | exact _root_.tendsto_sin_nat_mul_zero
  | solve | apply _root_.tendsto_sin_nat_mul_zero <;> assumption
  | solve | symm; apply _root_.tendsto_sin_nat_mul_zero <;> assumption

#print axioms recovered_4
alias «tendsto_sin_nat_mul_zero» := recovered_4

lemma recovered_5 :
    Tendsto (fun n : ℕ => Real.sin ((n : ℝ) * Real.pi)) atTop (𝓝 0) := by
  have h : (fun n : ℕ => Real.sin ((n : ℝ) * Real.pi)) = fun _ => (0 : ℝ) := by
    funext n
    simpa [mul_comm] using Real.sin_nat_mul_pi n
  simp

#print axioms recovered_5
alias «tendsto_sin_nat_mul_pi» := recovered_5

lemma recovered_6 {a b : ℝ} (h : a < b) :
    ∃ x ∈ Set.Icc a b, Irrational (x / (2 * Real.pi)) := by
  first
  | exact _root_.Real.exists_irrational_div_two_pi_in_Icc
  | exact _root_.Real.exists_irrational_div_two_pi_in_Icc (a := a) (b := b) (h := h)
  | solve | apply _root_.Real.exists_irrational_div_two_pi_in_Icc <;> assumption
  | solve | symm; apply _root_.Real.exists_irrational_div_two_pi_in_Icc <;> assumption

#print axioms recovered_6
alias «exists_irrational_div_two_pi_in_Icc» := recovered_6

lemma recovered_7 {x : ℝ}
    (hx : Irrational (x / (2 * Real.pi))) :
    ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => Real.sin ((n : ℝ) * x)) atTop (𝓝 l) := by
  first
  | exact _root_.Real.not_tendsto_sin_nat_mul_of_irrational
  | exact _root_.Real.not_tendsto_sin_nat_mul_of_irrational (x := x) (hx := hx)
  | solve | apply _root_.Real.not_tendsto_sin_nat_mul_of_irrational <;> assumption
  | solve | symm; apply _root_.Real.not_tendsto_sin_nat_mul_of_irrational <;> assumption

#print axioms recovered_7
alias «not_tendsto_sin_nat_mul_of_irrational» := recovered_7

theorem recovered_8 (a b : ℝ) (h : a < b) :
    ∃ x ∈ Set.Icc a b,
      ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => Real.sin ((n : ℝ) * x)) atTop (𝓝 l) := by
  first
  | exact _root_.Real.exists_nonconvergent_sin_nat_mul
  | exact _root_.Real.exists_nonconvergent_sin_nat_mul (a := a) (b := b) (h := h)
  | solve | apply _root_.Real.exists_nonconvergent_sin_nat_mul <;> assumption
  | solve | symm; apply _root_.Real.exists_nonconvergent_sin_nat_mul <;> assumption

#print axioms recovered_8
alias «exists_nonconvergent_sin_nat_mul» := recovered_8

def recovered_9 {S : Type u} (f : ℕ → S → ℝ) (g : S → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ x : S, |f n x - g x| < ε

                                                                        
                                                                

example : @recovered_9 = (by first | exact @_root_.uniformConverges | (apply _root_.uniformConverges <;> assumption) | (intros; apply _root_.uniformConverges <;> assumption)) := rfl
#print axioms recovered_9
abbrev uniformConverges {S : Type u} (f : ℕ → S → ℝ) (g : S → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ x : S, |f n x - g x| < ε

                                                                        
                                                                

theorem uniformConverges.recovered_10 {S : Type u} (f : ℕ → S → ℝ)
    (g : S → ℝ) (h : uniformConverges f g) : pointwiseConverges f g := by
  refine (pointwiseConverges_iff_abs_sub_lt f g).2 ?_
  intro x ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, ?_⟩
  intro n hn
  exact hN n hn x

#print axioms uniformConverges.recovered_10
alias «uniformConverges».«pointwiseConverges» := uniformConverges.recovered_10

lemma recovered_11 (N : ℕ) :
    ∃ x ∈ Set.Ioo (-1 : ℝ) 1, x ^ (2 * N) > (1 / 2 : ℝ) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.FunctionSequences.0.Real.exists_x_pow_even_ge_half")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.FunctionSequences.0.Real.exists_x_pow_even_ge_half") (N := N)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.FunctionSequences.0.Real.exists_x_pow_even_ge_half") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.FunctionSequences.0.Real.exists_x_pow_even_ge_half") <;> assumption

#print axioms recovered_11
alias «exists_x_pow_even_ge_half» := recovered_11

lemma recovered_12 :
    ¬ uniformConverges
      (fun n : ℕ => fun x : {x // x ∈ Set.Icc (-1 : ℝ) 1} => (x : ℝ) ^ (2 * n))
      (fun x : {x // x ∈ Set.Icc (-1 : ℝ) 1} =>
        if (x : ℝ) = 1 ∨ (x : ℝ) = -1 then (1 : ℝ) else 0) := by
  intro h
  have hε := h (1 / 2 : ℝ) (by norm_num)
  rcases hε with ⟨N, hN⟩
  rcases exists_x_pow_even_ge_half N with ⟨x, hx, hxpow⟩
  have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  let x' : {x // x ∈ Set.Icc (-1 : ℝ) 1} := ⟨x, hxIcc⟩
  have hxne1 : (x : ℝ) ≠ 1 := ne_of_lt hx.2
  have hxne_neg1 : (x : ℝ) ≠ -1 := ne_of_gt hx.1
  have hxg : (if (x' : ℝ) = 1 ∨ (x' : ℝ) = -1 then (1 : ℝ) else 0) = 0 := by
    have hxne1' : (x' : ℝ) ≠ 1 := by simpa using hxne1
    have hxne_neg1' : (x' : ℝ) ≠ -1 := by simpa using hxne_neg1
    have hnot : ¬ ((x' : ℝ) = 1 ∨ (x' : ℝ) = -1) := by
      intro h
      rcases h with h1 | h2
      · exact hxne1' h1
      · exact hxne_neg1' h2
    simp [hnot]
  have hbound : |(x : ℝ) ^ (2 * N)| < (1 / 2 : ℝ) := by
    simpa [hxg] using hN N (le_rfl) x'
  have hnonneg : 0 ≤ (x : ℝ) ^ (2 * N) := by
    have hx2_nonneg : 0 ≤ (x : ℝ) ^ 2 := by
      simpa [pow_two] using sq_nonneg (x : ℝ)
    have hpow_nonneg : 0 ≤ ((x : ℝ) ^ 2) ^ N := by
      exact pow_nonneg hx2_nonneg N
    simpa [pow_mul] using hpow_nonneg
  have hlt : (x : ℝ) ^ (2 * N) < (1 / 2 : ℝ) := by
    simpa [abs_of_nonneg hnonneg] using hbound
  linarith

#print axioms recovered_12
alias «not_uniformConverges_pow_even_on_unit_interval» := recovered_12

lemma recovered_13 {a : ℝ} (ha_pos : 0 < a)
    (ha_lt_one : a < 1) :
    uniformConverges
      (fun n : ℕ => fun x : {x // x ∈ Set.Icc (-a : ℝ) a} => (x : ℝ) ^ (2 * n))
      (fun _ => 0) := by
  intro ε hε
  have ha_abs : |a| < 1 := by
    have ha_nonneg : 0 ≤ a := le_of_lt ha_pos
    simpa [abs_of_nonneg ha_nonneg] using ha_lt_one
  have ha2_nonneg : 0 ≤ a ^ 2 := by
    simpa [pow_two] using sq_nonneg a
  have ha2_lt1 : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one a).2 ha_abs
  have hpow : Tendsto (fun n : ℕ => (a ^ 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha2_nonneg ha2_lt1
  have hpow' : Tendsto (fun n : ℕ => a ^ (2 * n)) atTop (𝓝 0) := by
    simpa [pow_mul] using hpow
  have hmem : Set.Iio ε ∈ 𝓝 (0 : ℝ) := by
    refine isOpen_Iio.mem_nhds ?_
    simpa using hε
  have h_event : ∀ᶠ n in atTop, a ^ (2 * n) ∈ Set.Iio ε :=
    hpow'.eventually_mem hmem
  rcases (eventually_atTop.1 h_event) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn x
  have hN' : a ^ (2 * n) < ε := by
    have hmem' : a ^ (2 * n) ∈ Set.Iio ε := hN n hn
    simpa [Set.mem_Iio] using hmem'
  have hxabs : |(x : ℝ)| ≤ a := by
    have hx : (x : ℝ) ∈ Set.Icc (-a) a := x.property
    exact (abs_le).2 ⟨hx.1, hx.2⟩
  have hpowle : |(x : ℝ) ^ (2 * n)| ≤ a ^ (2 * n) := by
    have hpowle' : |(x : ℝ)| ^ (2 * n) ≤ a ^ (2 * n) :=
      pow_le_pow_left₀ (abs_nonneg _) hxabs (2 * n)
    simpa [abs_pow] using hpowle'
  have hlt : |(x : ℝ) ^ (2 * n)| < ε := lt_of_le_of_lt hpowle hN'
  simpa [sub_zero] using hlt

#print axioms recovered_13
alias «uniformConverges_pow_even_on_subinterval» := recovered_13

noncomputable def recovered_14 {S : Type u} (A : Set S) (f : S → ℝ) : ℝ :=
  sSup ((fun x => |f x|) '' A)

                                                                    
                                                                          
                                       

theorem recovered_owner_equation_14 {S : Type u} (A : Set S) (f : S → ℝ) : recovered_14 (S := S) (A := A) (f := f) = (_root_.supNormOn A f) := by
  simp [recovered_14, _root_.supNormOn, Real.norm_eq_abs]

#print axioms recovered_owner_equation_14
#print axioms recovered_14
noncomputable abbrev uniformNormOn {S : Type u} (A : Set S) (f : S → ℝ) : ℝ :=
  sSup ((fun x => |f x|) '' A)

                                                                    
                                                                          
                                       

theorem recovered_15 {S : Type u}
    (f : ℕ → S → ℝ) (g : S → ℝ)
    (hbounded : ∀ n, BddAbove ((fun x => |f n x - g x|) '' (Set.univ : Set S))) :
    uniformConverges f g ↔
      Tendsto (fun n => uniformNormOn (Set.univ : Set S) (fun x => f n x - g x))
        atTop (𝓝 0) := by
  have abs_sub_le_uniformNormOn_univ :
      ∀ n x, |f n x - g x| ≤
        uniformNormOn (Set.univ : Set S) (fun x => f n x - g x) := by
    intro n x
    unfold uniformNormOn
    refine le_csSup (hbounded n) ?_
    refine ⟨x, ?_, rfl⟩
    simp
  have uniformNormOn_le_of_forall_abs_le :
      ∀ n ε, 0 ≤ ε → (∀ x, |f n x - g x| ≤ ε) →
        uniformNormOn (Set.univ : Set S) (fun x => f n x - g x) ≤ ε := by
    intro n ε hε hbound
    unfold uniformNormOn
    refine Real.sSup_le ?_ hε
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hbound x
  have uniformNormOn_nonneg :
      ∀ n, 0 ≤ uniformNormOn (Set.univ : Set S) (fun x => f n x - g x) := by
    intro n
    unfold uniformNormOn
    refine Real.sSup_nonneg ?_
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact abs_nonneg _
  constructor
  · intro hconv
    refine (Metric.tendsto_nhds.2 ?_)
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    rcases hconv (ε / 2) hε2 with ⟨N, hN⟩
    refine (eventually_atTop.2 ?_)
    refine ⟨N, ?_⟩
    intro n hn
    have hbound :
        uniformNormOn (Set.univ : Set S) (fun x => f n x - g x) ≤ ε / 2 := by
      refine uniformNormOn_le_of_forall_abs_le n (ε / 2) (le_of_lt hε2) ?_
      intro x
      exact le_of_lt (hN n hn x)
    have hnonneg := uniformNormOn_nonneg n
    have hlt : uniformNormOn (Set.univ : Set S) (fun x => f n x - g x) < ε := by
      have hhalf : ε / 2 < ε := by linarith
      exact lt_of_le_of_lt hbound hhalf
    simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hlt
  · intro htend ε hε
    have h_event :
        ∀ᶠ n in atTop,
          dist (uniformNormOn (Set.univ : Set S) (fun x => f n x - g x)) 0 < ε :=
      (Metric.tendsto_nhds.1 htend) ε hε
    rcases (eventually_atTop.1 h_event) with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn x
    have hdist :
        dist (uniformNormOn (Set.univ : Set S) (fun x => f n x - g x)) 0 < ε :=
      hN n hn
    have hnonneg := uniformNormOn_nonneg n
    have hlt :
        uniformNormOn (Set.univ : Set S) (fun x => f n x - g x) < ε := by
      simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hdist
    have hbound :
        |f n x - g x| ≤
          uniformNormOn (Set.univ : Set S) (fun x => f n x - g x) :=
      abs_sub_le_uniformNormOn_univ n x
    exact lt_of_le_of_lt hbound hlt

#print axioms recovered_15
alias «uniformConverges_iff_uniformNormOn_tendsto_zero» := recovered_15

theorem recovered_16 :
    uniformConverges
      (fun n : ℕ => fun x : {x // x ∈ Set.Icc (0 : ℝ) 1} =>
        (((Nat.succ n : ℝ) * (x : ℝ) +
            Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
          (Nat.succ n : ℝ)))
      (fun x : {x // x ∈ Set.Icc (0 : ℝ) 1} => (x : ℝ)) := by
  intro ε hε
  rcases (exists_nat_one_div_lt (K := ℝ) hε) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn x
  have hn1pos : 0 < (Nat.succ n : ℝ) := by
    exact_mod_cast (Nat.succ_pos n)
  have hn1ne : (Nat.succ n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero n)
  have hdiff :
      |(((Nat.succ n : ℝ) * (x : ℝ) +
            Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
          (Nat.succ n : ℝ) - (x : ℝ))|
        = |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| / (↑n + 1 : ℝ) := by
    have hdiff' :
        (((Nat.succ n : ℝ) * (x : ℝ) +
              Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
            (Nat.succ n : ℝ) - (x : ℝ))
          = Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ)) /
            (Nat.succ n : ℝ) := by
      field_simp [hn1ne]
      ring
    have hn1pos' : 0 < (↑n + 1 : ℝ) := by
      simpa using hn1pos
    calc
      |(((Nat.succ n : ℝ) * (x : ℝ) +
            Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
          (Nat.succ n : ℝ) - (x : ℝ))|
          = |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ)) /
              (Nat.succ n : ℝ)| := by
            simpa using congrArg abs hdiff'
      _ = |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| /
            |(Nat.succ n : ℝ)| := by
            simp [abs_div]
      _ = |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| / |(↑n + 1 : ℝ)| := by
            simp [Nat.cast_succ]
      _ = |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| / (↑n + 1 : ℝ) := by
            simp [abs_of_pos hn1pos']
  have hsinle :
      |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| ≤ (1 : ℝ) := by
    simpa using
      (Real.abs_sin_le_one ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ)))
  have hbound :
      |(((Nat.succ n : ℝ) * (x : ℝ) +
            Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
          (Nat.succ n : ℝ) - (x : ℝ))|
        ≤ 1 / (Nat.succ n : ℝ) := by
    have hinv_nonneg : 0 ≤ (Nat.succ n : ℝ)⁻¹ := by
      exact inv_nonneg.mpr (le_of_lt hn1pos)
    have hmul :
        |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| *
            (Nat.succ n : ℝ)⁻¹ ≤
          (1 : ℝ) * (Nat.succ n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hsinle hinv_nonneg
    have hdiv :
        |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| /
            (Nat.succ n : ℝ) ≤
          1 / (Nat.succ n : ℝ) := by
      simpa [div_eq_mul_inv] using hmul
    have hdiv' :
        |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| /
            (↑n + 1 : ℝ) ≤
          1 / (↑n + 1 : ℝ) := by
      simpa [Nat.cast_succ] using hdiv
    calc
      |(((Nat.succ n : ℝ) * (x : ℝ) +
            Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
          (Nat.succ n : ℝ) - (x : ℝ))|
          = |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| / (↑n + 1 : ℝ) := hdiff
      _ ≤ 1 / (↑n + 1 : ℝ) := hdiv'
      _ = 1 / (Nat.succ n : ℝ) := by
        simp [Nat.cast_succ]
  have hmono :
      1 / (Nat.succ n : ℝ) ≤ 1 / (Nat.succ N : ℝ) := by
    have hle : (Nat.succ N : ℝ) ≤ (Nat.succ n : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ hn)
    have hNpos : 0 < (Nat.succ N : ℝ) := by
      exact_mod_cast (Nat.succ_pos N)
    exact one_div_le_one_div_of_le hNpos hle
  have hbound' :
      |(((Nat.succ n : ℝ) * (x : ℝ) +
            Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
          (Nat.succ n : ℝ) - (x : ℝ))|
        ≤ 1 / (Nat.succ N : ℝ) := by
    exact le_trans hbound hmono
  exact lt_of_le_of_lt hbound' (by simpa using hN)

#print axioms recovered_16
alias «uniformConverges_nat_mul_add_sin_div_nat» := recovered_16

def recovered_17 {S : Type u} (f : ℕ → S → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N,
    uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) < ε

                                                                           
                                                                           
                                                                  

example : @recovered_17 = (by first | exact @_root_.SupNormCauchy | (apply _root_.SupNormCauchy <;> assumption) | (intros; apply _root_.SupNormCauchy <;> assumption)) := rfl
#print axioms recovered_17
abbrev uniformlyCauchy {S : Type u} (f : ℕ → S → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N,
    uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) < ε

                                                                           
                                                                           
                                                                  

theorem recovered_18 {S : Type u} (f : ℕ → S → ℝ)
    (hbounded : ∀ n, BddAbove ((fun x => |f n x|) '' (Set.univ : Set S))) :
    uniformlyCauchy f ↔ ∃ g : S → ℝ, uniformConverges f g := by
  classical
  constructor
  · intro hC
    have bddAbove_abs_sub_univ :
        ∀ m k, BddAbove ((fun x => |f m x - f k x|) '' (Set.univ : Set S)) := by
      intro m k
      rcases hbounded m with ⟨Mm, hMm⟩
      rcases hbounded k with ⟨Mk, hMk⟩
      refine ⟨Mm + Mk, ?_⟩
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      have hm : |f m x| ≤ Mm := hMm ⟨x, by simp, rfl⟩
      have hk : |f k x| ≤ Mk := hMk ⟨x, by simp, rfl⟩
      have hsum : |f m x - f k x| ≤ |f m x| + |f k x| := by
        simpa using (abs_sub_le (f m x) 0 (f k x))
      linarith
    have abs_sub_le_uniformNormOn_univ :
        ∀ m k x, |f m x - f k x| ≤
          uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) := by
      intro m k x
      unfold uniformNormOn
      refine le_csSup (bddAbove_abs_sub_univ m k) ?_
      refine ⟨x, by simp, rfl⟩
    have hpoint_cauchy : ∀ x, CauchySeq (fun n => f n x) := by
      intro x
      refine (Metric.cauchySeq_iff).2 ?_
      intro ε hε
      rcases hC ε hε with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro m hm k hk
      have hmk' :
          uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) < ε :=
        hN m hm k hk
      have hle : |f m x - f k x| ≤
          uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) :=
        abs_sub_le_uniformNormOn_univ m k x
      have hlt : |f m x - f k x| < ε := lt_of_le_of_lt hle hmk'
      simpa [Real.dist_eq] using hlt
    have hpoint :
        ∀ x, ∃ l, Tendsto (fun n => f n x) atTop (𝓝 l) := by
      intro x
      exact cauchySeq_tendsto_of_complete (hpoint_cauchy x)
    choose g hg using hpoint
    refine ⟨g, ?_⟩
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    rcases hC (ε / 2) hε2 with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro m hm x
    have h_event :
        ∀ᶠ k in atTop, f k x ∈ Metric.closedBall (f m x) (ε / 2) := by
      refine (eventually_atTop.2 ?_)
      refine ⟨N, ?_⟩
      intro k hk
      have hmk' :
          uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) < ε / 2 :=
        hN m hm k hk
      have hle : |f m x - f k x| ≤
          uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) :=
        abs_sub_le_uniformNormOn_univ m k x
      have hlt : |f m x - f k x| < ε / 2 := lt_of_le_of_lt hle hmk'
      have hdist : dist (f k x) (f m x) < ε / 2 := by
        have hdist' : dist (f m x) (f k x) < ε / 2 := by
          simpa [Real.dist_eq] using hlt
        simpa [dist_comm] using hdist'
      have hdist_le : dist (f k x) (f m x) ≤ ε / 2 := le_of_lt hdist
      simpa [Metric.mem_closedBall] using hdist_le
    have hxmem : g x ∈ Metric.closedBall (f m x) (ε / 2) := by
      have hclosed : IsClosed (Metric.closedBall (f m x) (ε / 2)) :=
        Metric.isClosed_closedBall
      exact hclosed.mem_of_tendsto (hg x) h_event
    have hdist' : dist (f m x) (g x) ≤ ε / 2 := by
      have hdist : dist (g x) (f m x) ≤ ε / 2 := by
        simpa [Metric.mem_closedBall] using hxmem
      simpa [dist_comm] using hdist
    have hle : |f m x - g x| ≤ ε / 2 := by
      simpa [Real.dist_eq] using hdist'
    have hhalf : ε / 2 < ε := by linarith
    exact lt_of_le_of_lt hle hhalf
  · rintro ⟨g, hconv⟩ ε hε
    have hε4 : 0 < ε / 4 := by linarith
    rcases hconv (ε / 4) hε4 with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro m hm k hk
    have hbound : ∀ x, |f m x - f k x| < ε / 2 := by
      intro x
      have hm' : |f m x - g x| < ε / 4 := hN m hm x
      have hk' : |f k x - g x| < ε / 4 := hN k hk x
      have hsum : |f m x - f k x| ≤ |f m x - g x| + |f k x - g x| := by
        simpa [abs_sub_comm] using (abs_sub_le (f m x) (g x) (f k x))
      have hsum_lt : |f m x - g x| + |f k x - g x| < ε / 2 := by linarith
      exact lt_of_le_of_lt hsum hsum_lt
    have hsup :
        uniformNormOn (Set.univ : Set S) (fun x => f m x - f k x) ≤ ε / 2 := by
      unfold uniformNormOn
      refine Real.sSup_le ?_ (by linarith)
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact le_of_lt (hbound x)
    have hhalf : ε / 2 < ε := by linarith
    exact lt_of_le_of_lt hsup hhalf

#print axioms recovered_18
alias «uniformlyCauchy_iff_exists_uniformLimit» := recovered_18
end Section01
end Chap06



end Recovery_F_babc4301ffad31ae0b545ffe
