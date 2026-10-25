import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section07_part2
import Analysis2_Tao_2022.Chap03.section07_part1
import ReasLib.Analysis.SpecialFunctions.Trigonometric
import ReasLib.Analysis.Weierstrass
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6ddf688de9dc486e54418f6d

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




section Chap03
section Section07

                                                                                      
                                                                                       
                                                                                             
                                                                
                                         

theorem recovered_0
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff : ∀ n : ℕ, DifferentiableOn ℝ (f (n + 1)) (Set.Icc a b))
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (h_summable :
      Summable
        (fun n : ℕ =>
          supNormOn (Set.Icc a b) (fun x => deriv (f (n + 1)) x)))
    (hx0 : ∃ x0 ∈ Set.Icc a b, Summable (fun n : ℕ => f (n + 1) x0)) :
    ∃ f_lim : ℝ → ℝ,
      DifferentiableOn ℝ f_lim (Set.Icc a b) ∧
        TendstoUniformlyOn
          (fun N x => (Finset.range N).sum (fun n => f (n + 1) x)) f_lim
          Filter.atTop (Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b,
          deriv f_lim x = tsum (fun n : ℕ => deriv (f (n + 1)) x) := by
  first
  | exact _root_.uniformLimit_of_summable_deriv_supNorm
  | exact _root_.uniformLimit_of_summable_deriv_supNorm (a := a) (b := b) (ha := ha) (f := f) (h_diff := h_diff) (h_diff_cont := h_diff_cont) (h_summable := h_summable) (hx0 := hx0)
  | solve | apply _root_.uniformLimit_of_summable_deriv_supNorm <;> assumption
  | solve | symm; apply _root_.uniformLimit_of_summable_deriv_supNorm <;> assumption

#print axioms recovered_0
alias «uniformLimit_of_summable_deriv_supNorm» := recovered_0

noncomputable def recovered_1 (x : ℝ) : ℝ :=
  ∑' n : ℕ,
    ((4 : ℝ) ^ (n + 1))⁻¹ * Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)

                                                                           

example : @recovered_1 = (by first | exact @_root_.Weierstrass.function | (apply _root_.Weierstrass.function <;> assumption) | (intros; apply _root_.Weierstrass.function <;> assumption)) := rfl
#print axioms recovered_1
noncomputable abbrev weierstrassFunction (x : ℝ) : ℝ :=
  ∑' n : ℕ,
    ((4 : ℝ) ^ (n + 1))⁻¹ * Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)

                                                                           

lemma recovered_2 (n : ℕ) :
    Continuous
      (fun x : ℝ =>
        ((4 : ℝ) ^ (n + 1))⁻¹ *
          Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)) := by
  first
  | exact _root_.Weierstrass.continuous_term
  | exact _root_.Weierstrass.continuous_term (n := n)
  | solve | apply _root_.Weierstrass.continuous_term <;> assumption
  | solve | symm; apply _root_.Weierstrass.continuous_term <;> assumption

#print axioms recovered_2
alias «helperForProposition_3_21_termContinuous» := recovered_2

lemma recovered_3 (n : ℕ) :
    ((4 : ℝ) ^ (n + 1))⁻¹ = (1 / 4 : ℝ) ^ (n + 1) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.coeff_eq")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.coeff_eq") (n := n)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.coeff_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.coeff_eq") <;> assumption

#print axioms recovered_3
alias «helperForProposition_3_21_coeffRewrite» := recovered_3

lemma recovered_4 :
    Summable (fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.summable_majorant")
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.summable_majorant") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.summable_majorant") <;> assumption

#print axioms recovered_4
alias «helperForProposition_3_21_majorantSummable» := recovered_4

lemma recovered_5 (n : ℕ) (x : ℝ) :
    ‖((4 : ℝ) ^ (n + 1))⁻¹ *
        Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)‖ ≤
      (1 / 4 : ℝ) ^ (n + 1) := by
  first
  | exact _root_.Weierstrass.norm_term_le
  | exact _root_.Weierstrass.norm_term_le (n := n) (x := x)
  | solve | apply _root_.Weierstrass.norm_term_le <;> assumption
  | solve | symm; apply _root_.Weierstrass.norm_term_le <;> assumption

#print axioms recovered_5
alias «helperForProposition_3_21_termNormBound» := recovered_5

theorem recovered_6 : Continuous weierstrassFunction := by
    simpa [weierstrassFunction] using
      (continuous_tsum
        (fun n : ℕ => helperForProposition_3_21_termContinuous n)
        helperForProposition_3_21_majorantSummable
        (fun n x => helperForProposition_3_21_termNormBound n x))
#print axioms recovered_6
alias «proposition_3_21» := recovered_6

lemma recovered_7 (θ : ℝ) :
    (Real.cos (θ + Real.pi / 2) - Real.cos θ = -(Real.sin θ + Real.cos θ)) ∧
      (Real.cos (θ + 3 * Real.pi / 2) - Real.cos θ = Real.sin θ - Real.cos θ) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.cos_quarter_turn_increments")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.cos_quarter_turn_increments") (θ := θ)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.cos_quarter_turn_increments") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecialFunctions.Trigonometric.0.Real.cos_quarter_turn_increments") <;> assumption

#print axioms recovered_7
alias «helperForProposition_3_22_cosQuarterTurns» := recovered_7

lemma recovered_8 (θ : ℝ) :
    ∃ j ∈ ({1, 3} : Set ℕ),
      1 ≤ |Real.cos (θ + (j : ℝ) * Real.pi / 2) - Real.cos θ| := by
  first
  | exact _root_.Real.exists_quarter_turn_cos_sub_ge_one
  | exact _root_.Real.exists_quarter_turn_cos_sub_ge_one (θ := θ)
  | solve | apply _root_.Real.exists_quarter_turn_cos_sub_ge_one <;> assumption
  | solve | symm; apply _root_.Real.exists_quarter_turn_cos_sub_ge_one <;> assumption

#print axioms recovered_8
alias «helperForProposition_3_22_phaseChoiceCore» := recovered_8

lemma recovered_9 (x : ℝ) (N : ℕ) :
    ∃ j ∈ ({1, 3} : Set ℕ),
      1 ≤
        |Real.cos ((((32 : ℝ) ^ (N + 1)) * Real.pi * x) + (j : ℝ) * Real.pi / 2) -
            Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x)| := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.phase_choice")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.phase_choice") (x := x) (N := N)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.phase_choice") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.phase_choice") <;> assumption

#print axioms recovered_9
alias «helperForProposition_3_22_phaseChoice» := recovered_9

noncomputable def recovered_10 (x : ℝ) (N : ℕ) : ℕ :=
  Classical.choose (helperForProposition_3_22_phaseChoice x N)

                                                                           

example : @recovered_10 = (by first | exact @_root_.Weierstrass.phaseIndex | (apply _root_.Weierstrass.phaseIndex <;> assumption) | (intros; apply _root_.Weierstrass.phaseIndex <;> assumption)) := rfl
#print axioms recovered_10
noncomputable abbrev helperForProposition_3_22_phaseIndex (x : ℝ) (N : ℕ) : ℕ :=
  Classical.choose (helperForProposition_3_22_phaseChoice x N)

                                                                           

lemma recovered_11 (x : ℝ) (N : ℕ) :
    helperForProposition_3_22_phaseIndex x N ∈ ({1, 3} : Set ℕ) := by
  exact (Classical.choose_spec (helperForProposition_3_22_phaseChoice x N)).1
#print axioms recovered_11
alias «helperForProposition_3_22_phaseIndex_mem» := recovered_11

lemma recovered_12 (x : ℝ) (N : ℕ) :
    1 ≤
      |Real.cos
            ((((32 : ℝ) ^ (N + 1)) * Real.pi * x) +
              (helperForProposition_3_22_phaseIndex x N : ℝ) * Real.pi / 2) -
          Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x)| := by
  exact (Classical.choose_spec (helperForProposition_3_22_phaseChoice x N)).2
#print axioms recovered_12
alias «helperForProposition_3_22_phaseIndex_largeCosIncrement» := recovered_12

lemma recovered_13 (x : ℝ) (N : ℕ) :
    0 < (helperForProposition_3_22_phaseIndex x N : ℝ) := by
  have hmem := helperForProposition_3_22_phaseIndex_mem x N
  have hcases :
      helperForProposition_3_22_phaseIndex x N = 1 ∨
        helperForProposition_3_22_phaseIndex x N = 3 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  rcases hcases with h1 | h3
  · norm_num [h1]
  · norm_num [h3]
#print axioms recovered_13
alias «helperForProposition_3_22_phaseIndex_pos» := recovered_13

noncomputable def recovered_14 (x : ℝ) (N : ℕ) : ℝ :=
  (helperForProposition_3_22_phaseIndex x N : ℝ) / (2 * (32 : ℝ) ^ (N + 1))

                                                                   

example : @recovered_14 = (by first | exact @_root_.Weierstrass.scale | (apply _root_.Weierstrass.scale <;> assumption) | (intros; apply _root_.Weierstrass.scale <;> assumption)) := rfl
#print axioms recovered_14
noncomputable abbrev helperForProposition_3_22_scale (x : ℝ) (N : ℕ) : ℝ :=
  (helperForProposition_3_22_phaseIndex x N : ℝ) / (2 * (32 : ℝ) ^ (N + 1))

                                                                   

lemma recovered_15 (x : ℝ) (N : ℕ) :
    0 < helperForProposition_3_22_scale x N := by
  unfold helperForProposition_3_22_scale
  refine div_pos (helperForProposition_3_22_phaseIndex_pos x N) ?_
  positivity
#print axioms recovered_15
alias «helperForProposition_3_22_scale_pos» := recovered_15

lemma recovered_16 (x : ℝ) (N : ℕ) :
    helperForProposition_3_22_phaseIndex x N = 1 ∨
      helperForProposition_3_22_phaseIndex x N = 3 := by
  have hmem := helperForProposition_3_22_phaseIndex_mem x N
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
#print axioms recovered_16
alias «helperForProposition_3_22_phaseIndex_eq_one_or_three» := recovered_16

lemma recovered_17 (x : ℝ) (N : ℕ) :
    (helperForProposition_3_22_phaseIndex x N : ℝ) ≤ 3 := by
  rcases helperForProposition_3_22_phaseIndex_eq_one_or_three x N with h1 | h3
  · norm_num [h1]
  · norm_num [h3]
#print axioms recovered_17
alias «helperForProposition_3_22_phaseIndex_le_three» := recovered_17

lemma recovered_18 (x : ℝ) (N : ℕ) :
    helperForProposition_3_22_scale x N ≤ (3 : ℝ) / (2 * (32 : ℝ) ^ (N + 1)) := by
  unfold helperForProposition_3_22_scale
  refine div_le_div_of_nonneg_right ?_ ?_
  · exact helperForProposition_3_22_phaseIndex_le_three x N
  · positivity
#print axioms recovered_18
alias «helperForProposition_3_22_scale_le_three_div» := recovered_18

lemma recovered_19 :
    Filter.Tendsto (fun N : ℕ => (3 : ℝ) / (2 * (32 : ℝ) ^ (N + 1)))
      Filter.atTop (nhds (0 : ℝ)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.tendsto_scale_bound")
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.tendsto_scale_bound") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.tendsto_scale_bound") <;> assumption

#print axioms recovered_19
alias «helperForProposition_3_22_threeDivPow_tendsto_zero» := recovered_19

lemma recovered_20 (x : ℝ) :
    Filter.Tendsto (fun N : ℕ => helperForProposition_3_22_scale x N)
      Filter.atTop (nhds (0 : ℝ)) := by
  have hconst0 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hconst0
    helperForProposition_3_22_threeDivPow_tendsto_zero ?_ ?_
  · exact fun N => le_of_lt (helperForProposition_3_22_scale_pos x N)
  · exact fun N => helperForProposition_3_22_scale_le_three_div x N
#print axioms recovered_20
alias «helperForProposition_3_22_scale_tendsto_zero» := recovered_20

lemma recovered_21 (x : ℝ) :
    Filter.Tendsto (fun N : ℕ => helperForProposition_3_22_scale x N)
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.2 ?_
  exact ⟨
    helperForProposition_3_22_scale_tendsto_zero x,
    Filter.Eventually.of_forall (fun N => helperForProposition_3_22_scale_pos x N)
  ⟩
#print axioms recovered_21
alias «helperForProposition_3_22_scale_tendsto_nhdsWithin_zero» := recovered_21

lemma recovered_22
    {q : ℕ → ℝ} (hbound : ∀ N : ℕ, (8 : ℝ) ^ N ≤ |q N|) (L : ℝ) :
    ¬ Filter.Tendsto q Filter.atTop (nhds L) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.not_tendsto_of_pow_le_abs")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.not_tendsto_of_pow_le_abs") (q := q) (hbound := hbound) (L := L)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.not_tendsto_of_pow_le_abs") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.not_tendsto_of_pow_le_abs") <;> assumption

#print axioms recovered_22
alias «helperForProposition_3_22_notTendsto_of_absLowerBound» := recovered_22

noncomputable def recovered_23 (n : ℕ) (x : ℝ) : ℝ :=
  ((4 : ℝ) ^ (n + 1))⁻¹ * Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)

                                                                                            

example : @recovered_23 = (by first | exact @_root_.Weierstrass.term | (apply _root_.Weierstrass.term <;> assumption) | (intros; apply _root_.Weierstrass.term <;> assumption)) := rfl
#print axioms recovered_23
noncomputable abbrev helperForProposition_3_22_term (n : ℕ) (x : ℝ) : ℝ :=
  ((4 : ℝ) ^ (n + 1))⁻¹ * Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)

                                                                                            

lemma recovered_24 (x : ℝ) :
    Summable (fun n : ℕ => helperForProposition_3_22_term n x) := by
  have hsummable_norm :
      Summable (fun n : ℕ => ‖helperForProposition_3_22_term n x‖) := by
    refine Summable.of_nonneg_of_le
      (f := fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1))
      (g := fun n : ℕ => ‖helperForProposition_3_22_term n x‖)
      (fun n => by positivity)
      ?_
      helperForProposition_3_21_majorantSummable
    intro n
    simpa [helperForProposition_3_22_term] using
      helperForProposition_3_21_termNormBound n x
  exact (summable_norm_iff.mp hsummable_norm)
#print axioms recovered_24
alias «helperForProposition_3_22_termSummable» := recovered_24

lemma recovered_25
    (x : ℝ) (N n : ℕ) (hn : N < n) :
    Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * (x + helperForProposition_3_22_scale x N)) =
      Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x) := by
  rcases Nat.exists_eq_add_of_lt hn with ⟨k, hk⟩
  have hshift :
      ((32 : ℝ) ^ (n + 1)) * Real.pi * helperForProposition_3_22_scale x N =
        ((helperForProposition_3_22_phaseIndex x N * 8 * 32 ^ k : ℕ) : ℝ) *
          (2 * Real.pi) := by
    have hn1 : n + 1 = (N + 1) + (k + 1) := by omega
    have hpowN_ne : ((32 : ℝ) ^ (N + 1)) ≠ 0 := by positivity
    calc
      ((32 : ℝ) ^ (n + 1)) * Real.pi * helperForProposition_3_22_scale x N
          = ((32 : ℝ) ^ ((N + 1) + (k + 1))) * Real.pi *
              helperForProposition_3_22_scale x N := by simpa [hn1]
      _ = ((32 : ℝ) ^ (N + 1) * (32 : ℝ) ^ (k + 1)) * Real.pi *
            helperForProposition_3_22_scale x N := by rw [pow_add]
      _ = (((helperForProposition_3_22_phaseIndex x N : ℝ) * (32 : ℝ) ^ (k + 1)) *
            Real.pi / 2) := by
            unfold helperForProposition_3_22_scale
            field_simp [hpowN_ne]
      _ = ((helperForProposition_3_22_phaseIndex x N * 8 * 32 ^ k : ℕ) : ℝ) *
            (2 * Real.pi) := by
            calc
              (((helperForProposition_3_22_phaseIndex x N : ℝ) * (32 : ℝ) ^ (k + 1)) *
                  Real.pi / 2)
                  = ((helperForProposition_3_22_phaseIndex x N : ℝ) * 8 * ((32 : ℝ) ^ k)) *
                      (2 * Real.pi) := by
                        ring_nf
              _ = ((helperForProposition_3_22_phaseIndex x N * 8 * 32 ^ k : ℕ) : ℝ) *
                    (2 * Real.pi) := by
                      norm_num [Nat.cast_mul, Nat.cast_pow, mul_assoc, mul_left_comm, mul_comm]
  calc
    Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * (x + helperForProposition_3_22_scale x N))
        = Real.cos ((((32 : ℝ) ^ (n + 1)) * Real.pi * x) +
            (((32 : ℝ) ^ (n + 1)) * Real.pi * helperForProposition_3_22_scale x N)) := by
            ring_nf
    _ = Real.cos ((((32 : ℝ) ^ (n + 1)) * Real.pi * x) +
          (((helperForProposition_3_22_phaseIndex x N * 8 * 32 ^ k : ℕ) : ℝ) *
            (2 * Real.pi))) := by rw [hshift]
    _ = Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x) := by
          simpa [add_assoc] using
            Real.cos_add_nat_mul_two_pi
              ((((32 : ℝ) ^ (n + 1)) * Real.pi * x))
              (helperForProposition_3_22_phaseIndex x N * 8 * 32 ^ k)
#print axioms recovered_25
alias «helperForProposition_3_22_tailCosCancellationAtChosenScale» := recovered_25

lemma recovered_26 (N : ℕ) :
    ((4 : ℝ) ^ (N + 1))⁻¹ * ((32 : ℝ) ^ (N + 1)) = (8 : ℝ) ^ (N + 1) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.pow_ratio")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.pow_ratio") (N := N)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.pow_ratio") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.pow_ratio") <;> assumption

#print axioms recovered_26
alias «helperForProposition_3_22_powRatio» := recovered_26

lemma recovered_27
    (n : ℕ) (x h : ℝ) (hh : 0 < h) :
    |((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h)| ≤
      Real.pi * (8 : ℝ) ^ (n + 1) := by
  let c : ℝ := ((32 : ℝ) ^ (n + 1)) * Real.pi
  have hterm_xh :
      helperForProposition_3_22_term n (x + h) =
        ((4 : ℝ) ^ (n + 1))⁻¹ * Real.cos (c * (x + h)) := by
    simp [helperForProposition_3_22_term, c, mul_assoc, mul_left_comm, mul_comm]
  have hterm_x :
      helperForProposition_3_22_term n x =
        ((4 : ℝ) ^ (n + 1))⁻¹ * Real.cos (c * x) := by
    simp [helperForProposition_3_22_term, c, mul_assoc, mul_left_comm, mul_comm]
  have hterm_diff :
      helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x =
        ((4 : ℝ) ^ (n + 1))⁻¹ * (Real.cos (c * (x + h)) - Real.cos (c * x)) := by
    rw [hterm_xh, hterm_x]
    ring
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    positivity
  have hcoeff_nonneg : 0 ≤ ((4 : ℝ) ^ (n + 1))⁻¹ := by positivity
  have hcos : |Real.cos (c * (x + h)) - Real.cos (c * x)| ≤ |c * (x + h) - c * x| :=
    Real.abs_cos_sub_cos_le (c * (x + h)) (c * x)
  calc
    |((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h)|
        = |(((4 : ℝ) ^ (n + 1))⁻¹ * (Real.cos (c * (x + h)) - Real.cos (c * x))) / h| := by
            rw [hterm_diff]
    _ =
        |((4 : ℝ) ^ (n + 1))⁻¹ * (Real.cos (c * (x + h)) - Real.cos (c * x))| / |h| := by
          rw [abs_div]
    _ = (((4 : ℝ) ^ (n + 1))⁻¹ * |Real.cos (c * (x + h)) - Real.cos (c * x)|) / h := by
          rw [abs_mul, abs_of_nonneg hcoeff_nonneg, abs_of_pos hh]
    _ ≤ (((4 : ℝ) ^ (n + 1))⁻¹ * |c * (x + h) - c * x|) / h := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcos hcoeff_nonneg)
            (le_of_lt hh)
    _ = (((4 : ℝ) ^ (n + 1))⁻¹ * (c * h)) / h := by
          congr 1
          have hlin : c * (x + h) - c * x = c * h := by ring
          rw [hlin, abs_of_nonneg (mul_nonneg hc_nonneg (le_of_lt hh))]
    _ = ((4 : ℝ) ^ (n + 1))⁻¹ * c := by field_simp [hh.ne']
    _ = Real.pi * (8 : ℝ) ^ (n + 1) := by
          dsimp [c]
          calc
            ((4 : ℝ) ^ (n + 1))⁻¹ * (((32 : ℝ) ^ (n + 1)) * Real.pi)
                = (((4 : ℝ) ^ (n + 1))⁻¹ * ((32 : ℝ) ^ (n + 1))) * Real.pi := by ring
            _ = ((8 : ℝ) ^ (n + 1)) * Real.pi := by
                  rw [helperForProposition_3_22_powRatio n]
            _ = Real.pi * (8 : ℝ) ^ (n + 1) := by ring
#print axioms recovered_27
alias «helperForProposition_3_22_termDifferenceQuotientBound» := recovered_27

lemma recovered_28 (N : ℕ) :
    (∑ n ∈ Finset.range N, (8 : ℝ) ^ (n + 1)) ≤ (8 / 7 : ℝ) * (8 : ℝ) ^ N := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.sum_pow_le")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.sum_pow_le") (N := N)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.sum_pow_le") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.sum_pow_le") <;> assumption

#print axioms recovered_28
alias «helperForProposition_3_22_geometricBound» := recovered_28

lemma recovered_29 (N j : ℕ) (hjpos : 0 < (j : ℝ)) :
    ((4 : ℝ) ^ (N + 1))⁻¹ / ((j : ℝ) / (2 * (32 : ℝ) ^ (N + 1))) =
      ((16 : ℝ) / j) * (8 : ℝ) ^ N := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.coeff_div_scale")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.coeff_div_scale") (N := N) (j := j) (hjpos := hjpos)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.coeff_div_scale") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Weierstrass.0.Weierstrass.coeff_div_scale") <;> assumption

#print axioms recovered_29
alias «helperForProposition_3_22_coeffOverScale» := recovered_29

lemma recovered_30 (x : ℝ) (N : ℕ) :
    let h := helperForProposition_3_22_scale x N
    ((weierstrassFunction (x + h) - weierstrassFunction x) / h)
      =
      (((helperForProposition_3_22_term N (x + h) - helperForProposition_3_22_term N x) / h)
        +
        ∑ n ∈ Finset.range N,
          ((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h)) := by
  let h := helperForProposition_3_22_scale x N
  have hs1 : Summable (fun n : ℕ => helperForProposition_3_22_term n (x + h)) :=
    helperForProposition_3_22_termSummable (x + h)
  have hs2 : Summable (fun n : ℕ => helperForProposition_3_22_term n x) :=
    helperForProposition_3_22_termSummable x
  have hscale_ne : h ≠ 0 := by
    exact ne_of_gt (by simpa [h] using helperForProposition_3_22_scale_pos x N)
  have htsub :
      (∑' n : ℕ,
          (helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x))
        =
        (∑' n : ℕ, helperForProposition_3_22_term n (x + h))
          -
          (∑' n : ℕ, helperForProposition_3_22_term n x) := by
    simpa using (Summable.tsum_sub hs1 hs2)
  have hmul :
      (∑' n : ℕ,
          ((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h))
        =
        ((∑' n : ℕ,
            (helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x)) / h) :=
      by
        have hsdiff :
            Summable
              (fun n : ℕ =>
                helperForProposition_3_22_term n (x + h) -
                  helperForProposition_3_22_term n x) :=
          hs1.sub hs2
        have hpoint :
            (fun n : ℕ =>
              (helperForProposition_3_22_term n (x + h) -
                  helperForProposition_3_22_term n x) / h)
              =
              (fun n : ℕ =>
                h⁻¹ *
                  (helperForProposition_3_22_term n (x + h) -
                    helperForProposition_3_22_term n x)) := by
              funext n
              simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
        rw [hpoint]
        calc
          (∑' n : ℕ,
              h⁻¹ *
                (helperForProposition_3_22_term n (x + h) -
                  helperForProposition_3_22_term n x))
              = h⁻¹ *
                  (∑' n : ℕ,
                    (helperForProposition_3_22_term n (x + h) -
                      helperForProposition_3_22_term n x)) := by
                    simpa using (Summable.tsum_mul_left h⁻¹ hsdiff)
          _ =
              ((∑' n : ℕ,
                  (helperForProposition_3_22_term n (x + h) -
                    helperForProposition_3_22_term n x)) / h) := by
                simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have htail_zero :
      ∀ m : ℕ,
        ((helperForProposition_3_22_term (m + (N + 1)) (x + h) -
            helperForProposition_3_22_term (m + (N + 1)) x) / h) = 0 := by
    intro m
    have hn : N < m + (N + 1) := by omega
    have hcosEq :
        Real.cos (((32 : ℝ) ^ ((m + (N + 1)) + 1)) * Real.pi * (x + h))
          =
          Real.cos (((32 : ℝ) ^ ((m + (N + 1)) + 1)) * Real.pi * x) := by
      simpa [h] using
        helperForProposition_3_22_tailCosCancellationAtChosenScale x N (m + (N + 1)) hn
    simp [helperForProposition_3_22_term, hcosEq]
  have hsplit :
      (∑' n : ℕ,
          ((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h))
        =
        (∑ n ∈ Finset.range (N + 1),
          ((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h)) :=
      by
        refine (tsum_eq_sum (s := Finset.range (N + 1)) ?_)
        intro n hn
        have hle : N + 1 ≤ n := by
          exact Nat.not_lt.mp (by simpa [Finset.mem_range] using hn)
        have hEq := htail_zero (n - (N + 1))
        have hindex : n - (N + 1) + (N + 1) = n := Nat.sub_add_cancel hle
        simpa [hindex, add_comm, add_left_comm, add_assoc] using hEq
  have hsplit2 :
      (∑ n ∈ Finset.range (N + 1),
        ((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h))
        =
        (((helperForProposition_3_22_term N (x + h) - helperForProposition_3_22_term N x) / h)
          +
          ∑ n ∈ Finset.range N,
            ((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) /
              h)) := by
    simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
  calc
    ((weierstrassFunction (x + h) - weierstrassFunction x) / h)
        =
        (((∑' n : ℕ, helperForProposition_3_22_term n (x + h)) -
            (∑' n : ℕ, helperForProposition_3_22_term n x)) / h) := by
              simp [weierstrassFunction, helperForProposition_3_22_term]
    _ =
        (∑' n : ℕ,
          ((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h)) :=
          by rw [hmul, htsub]
    _ =
        (∑ n ∈ Finset.range (N + 1),
          ((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h)) :=
          hsplit
    _ =
        (((helperForProposition_3_22_term N (x + h) - helperForProposition_3_22_term N x) / h)
          +
          ∑ n ∈ Finset.range N,
            ((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h)) :=
          hsplit2
#print axioms recovered_30
alias «helperForProposition_3_22_differenceQuotientSplitAtScale» := recovered_30

lemma recovered_31 (x : ℝ) (N : ℕ) :
    let h := helperForProposition_3_22_scale x N
    ((16 / 3 : ℝ) * (8 : ℝ) ^ N) ≤
      |((helperForProposition_3_22_term N (x + h) - helperForProposition_3_22_term N x) / h)| := by
  let j : ℕ := helperForProposition_3_22_phaseIndex x N
  let h : ℝ := helperForProposition_3_22_scale x N
  let delta : ℝ :=
    Real.cos ((((32 : ℝ) ^ (N + 1)) * Real.pi * x) + (j : ℝ) * Real.pi / 2) -
      Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x)
  have hj_cases : j = 1 ∨ j = 3 := by
    simpa [j] using helperForProposition_3_22_phaseIndex_eq_one_or_three x N
  have hj_pos : 0 < (j : ℝ) := by
    simpa [j] using helperForProposition_3_22_phaseIndex_pos x N
  have hinc : 1 ≤ |delta| := by
    simpa [delta, j] using helperForProposition_3_22_phaseIndex_largeCosIncrement x N
  have harg : ((32 : ℝ) ^ (N + 1)) * Real.pi * h = (j : ℝ) * Real.pi / 2 := by
    dsimp [h, j, helperForProposition_3_22_scale]
    have hpow_ne : ((32 : ℝ) ^ (N + 1)) ≠ 0 := by positivity
    field_simp [hpow_ne]
  have hcos_rewrite :
      Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * (x + h)) -
          Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x) =
        delta := by
    have hlin :
        ((32 : ℝ) ^ (N + 1)) * Real.pi * (x + h)
          = (((32 : ℝ) ^ (N + 1)) * Real.pi * x) +
              (((32 : ℝ) ^ (N + 1)) * Real.pi * h) := by
      ring
    dsimp [delta]
    rw [hlin, harg]
  have hcoef : ((4 : ℝ) ^ (N + 1))⁻¹ / h = ((16 : ℝ) / j) * (8 : ℝ) ^ N := by
    dsimp [h, j]
    exact helperForProposition_3_22_coeffOverScale N (helperForProposition_3_22_phaseIndex x N)
      (helperForProposition_3_22_phaseIndex_pos x N)
  have hterm_rewrite :
      ((helperForProposition_3_22_term N (x + h) - helperForProposition_3_22_term N x) / h)
        = (((16 : ℝ) / j) * (8 : ℝ) ^ N) * delta := by
    have hterm_xh :
        helperForProposition_3_22_term N (x + h)
          = ((4 : ℝ) ^ (N + 1))⁻¹ *
              Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * (x + h)) := by
      simp [helperForProposition_3_22_term]
    have hterm_x :
        helperForProposition_3_22_term N x
          = ((4 : ℝ) ^ (N + 1))⁻¹ *
              Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x) := by
      simp [helperForProposition_3_22_term]
    calc
      ((helperForProposition_3_22_term N (x + h) - helperForProposition_3_22_term N x) / h)
          = ((((4 : ℝ) ^ (N + 1))⁻¹ *
              (Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * (x + h)) -
                Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x))) / h) := by
                rw [hterm_xh, hterm_x]
                ring
      _ = ((((4 : ℝ) ^ (N + 1))⁻¹ * delta) / h) := by rw [hcos_rewrite]
      _ = (((4 : ℝ) ^ (N + 1))⁻¹ / h) * delta := by ring
      _ = (((16 : ℝ) / j) * (8 : ℝ) ^ N) * delta := by rw [hcoef]
  have hcoef_ge : (16 / 3 : ℝ) ≤ (16 : ℝ) / j := by
    rcases hj_cases with h1 | h3
    · norm_num [h1]
    · norm_num [h3]
  have hcoef_nonneg : 0 ≤ (16 : ℝ) / j := by
    rcases hj_cases with h1 | h3
    · norm_num [h1]
    · norm_num [h3]
  have hpow_nonneg : 0 ≤ (8 : ℝ) ^ N := by positivity
  have hmain : ((16 / 3 : ℝ) * (8 : ℝ) ^ N) ≤ ((16 : ℝ) / j) * (8 : ℝ) ^ N := by
    exact mul_le_mul_of_nonneg_right hcoef_ge hpow_nonneg
  have hprod :
      ((16 / 3 : ℝ) * (8 : ℝ) ^ N) * 1 ≤ (((16 : ℝ) / j) * (8 : ℝ) ^ N) * |delta| := by
    exact mul_le_mul hmain hinc (by norm_num) (mul_nonneg hcoef_nonneg hpow_nonneg)
  have hcoef_abs :
      |(((16 : ℝ) / j) * (8 : ℝ) ^ N * delta)| = (((16 : ℝ) / j) * (8 : ℝ) ^ N) * |delta| := by
    calc
      |(((16 : ℝ) / j) * (8 : ℝ) ^ N * delta)|
          = |((16 : ℝ) / j) * (8 : ℝ) ^ N| * |delta| := by rw [abs_mul]
      _ = (((16 : ℝ) / j) * (8 : ℝ) ^ N) * |delta| := by
            rw [abs_of_nonneg (mul_nonneg hcoef_nonneg hpow_nonneg)]
  calc
    ((16 / 3 : ℝ) * (8 : ℝ) ^ N)
        = ((16 / 3 : ℝ) * (8 : ℝ) ^ N) * 1 := by ring
    _ ≤ (((16 : ℝ) / j) * (8 : ℝ) ^ N) * |delta| := hprod
    _ = |(((16 : ℝ) / j) * (8 : ℝ) ^ N * delta)| := by
          exact hcoef_abs.symm
    _ = |((helperForProposition_3_22_term N (x + h) - helperForProposition_3_22_term N x) / h)| := by
          rw [hterm_rewrite]
#print axioms recovered_31
alias «helperForProposition_3_22_dominantTermLowerBoundAtScale» := recovered_31

lemma recovered_32 (x : ℝ) (N : ℕ) :
    let h := helperForProposition_3_22_scale x N
    |∑ n ∈ Finset.range N,
        ((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h)|
      ≤ (8 * Real.pi / 7 : ℝ) * (8 : ℝ) ^ N := by
  let h : ℝ := helperForProposition_3_22_scale x N
  have hpos : 0 < h := by simpa [h] using helperForProposition_3_22_scale_pos x N
  have hsum_bound :
      (∑ n ∈ Finset.range N,
        |((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h)|)
        ≤
        (∑ n ∈ Finset.range N, Real.pi * (8 : ℝ) ^ (n + 1)) := by
    refine Finset.sum_le_sum ?_
    intro n hn
    exact helperForProposition_3_22_termDifferenceQuotientBound n x h hpos
  have hgeom :
      (∑ n ∈ Finset.range N, (8 : ℝ) ^ (n + 1)) ≤ (8 / 7 : ℝ) * (8 : ℝ) ^ N :=
    helperForProposition_3_22_geometricBound N
  have hpi_nonneg : 0 ≤ Real.pi := by positivity
  calc
    |∑ n ∈ Finset.range N,
        ((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h)|
        ≤
        ∑ n ∈ Finset.range N,
          |((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ n ∈ Finset.range N, Real.pi * (8 : ℝ) ^ (n + 1)) := hsum_bound
    _ = Real.pi * (∑ n ∈ Finset.range N, (8 : ℝ) ^ (n + 1)) := by
          simp [Finset.mul_sum]
    _ ≤ Real.pi * ((8 / 7 : ℝ) * (8 : ℝ) ^ N) :=
          mul_le_mul_of_nonneg_left hgeom hpi_nonneg
    _ = (8 * Real.pi / 7 : ℝ) * (8 : ℝ) ^ N := by ring
#print axioms recovered_32
alias «helperForProposition_3_22_remainderBoundAtScale» := recovered_32

lemma recovered_33 (x : ℝ) :
    ∀ N : ℕ,
      (8 : ℝ) ^ N ≤
        |(weierstrassFunction (x + helperForProposition_3_22_scale x N) -
            weierstrassFunction x) /
          helperForProposition_3_22_scale x N| := by
  intro N
  let h : ℝ := helperForProposition_3_22_scale x N
  let dominant : ℝ :=
    ((helperForProposition_3_22_term N (x + h) - helperForProposition_3_22_term N x) / h)
  let remainder : ℝ :=
    ∑ n ∈ Finset.range N,
      ((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h)
  let dq : ℝ :=
    (weierstrassFunction (x + h) - weierstrassFunction x) / h
  have hsplit : dq = dominant + remainder := by
    simpa [h, dominant, remainder, dq] using
      helperForProposition_3_22_differenceQuotientSplitAtScale x N
  have hdominant : ((16 / 3 : ℝ) * (8 : ℝ) ^ N) ≤ |dominant| := by
    simpa [h, dominant] using helperForProposition_3_22_dominantTermLowerBoundAtScale x N
  have hrem : |remainder| ≤ (8 * Real.pi / 7 : ℝ) * (8 : ℝ) ^ N := by
    simpa [h, remainder] using helperForProposition_3_22_remainderBoundAtScale x N
  have hreverse : |dominant| - |remainder| ≤ |dq| := by
    have hdom_le : |dominant| ≤ |dq| + |remainder| := by
      have hdom_eq : dominant = dq - remainder := by linarith [hsplit]
      calc
        |dominant| = |dq - remainder| := by rw [hdom_eq]
        _ ≤ |dq| + |remainder| := abs_sub dq remainder
    linarith
  have hdom_minus_bound :
      ((16 / 3 : ℝ) * (8 : ℝ) ^ N) - ((8 * Real.pi / 7 : ℝ) * (8 : ℝ) ^ N) ≤ |dq| := by
    linarith [hdominant, hrem, hreverse]
  have hconst : (1 : ℝ) ≤ (16 / 3 : ℝ) - (8 * Real.pi / 7 : ℝ) := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith
  have hpow_nonneg : 0 ≤ (8 : ℝ) ^ N := by positivity
  have hscaled :
      (8 : ℝ) ^ N ≤
        ((16 / 3 : ℝ) * (8 : ℝ) ^ N) - ((8 * Real.pi / 7 : ℝ) * (8 : ℝ) ^ N) := by
    have hm :
        (1 : ℝ) * (8 : ℝ) ^ N ≤ ((16 / 3 : ℝ) - (8 * Real.pi / 7 : ℝ)) * (8 : ℝ) ^ N :=
      mul_le_mul_of_nonneg_right hconst hpow_nonneg
    have hm' :
        (8 : ℝ) ^ N ≤ ((16 / 3 : ℝ) - (8 * Real.pi / 7 : ℝ)) * (8 : ℝ) ^ N := by
      simpa using hm
    calc
      (8 : ℝ) ^ N ≤ ((16 / 3 : ℝ) - (8 * Real.pi / 7 : ℝ)) * (8 : ℝ) ^ N := hm'
      _ = ((16 / 3 : ℝ) * (8 : ℝ) ^ N) - ((8 * Real.pi / 7 : ℝ) * (8 : ℝ) ^ N) := by ring
  have htarget : (8 : ℝ) ^ N ≤ |dq| := le_trans hscaled hdom_minus_bound
  simpa [dq, h] using htarget
#print axioms recovered_33
alias «helperForProposition_3_22_differenceQuotientLowerBoundAtChosenScale» := recovered_33

lemma recovered_34 (x L : ℝ) :
    ¬ Filter.Tendsto
      (fun N : ℕ =>
        (weierstrassFunction (x + helperForProposition_3_22_scale x N) -
            weierstrassFunction x) /
          helperForProposition_3_22_scale x N)
      Filter.atTop (nhds L) := by
  exact helperForProposition_3_22_notTendsto_of_absLowerBound
    (q :=
      fun N : ℕ =>
        (weierstrassFunction (x + helperForProposition_3_22_scale x N) -
            weierstrassFunction x) /
          helperForProposition_3_22_scale x N)
    (helperForProposition_3_22_differenceQuotientLowerBoundAtChosenScale x)
    L
#print axioms recovered_34
alias «helperForProposition_3_22_notTendstoAlongChosenScales» := recovered_34

lemma recovered_35
    (x : ℝ) (hx : DifferentiableAt ℝ weierstrassFunction x) :
    ∃ L : ℝ,
      Filter.Tendsto
        (fun N : ℕ =>
          (weierstrassFunction (x + helperForProposition_3_22_scale x N) -
              weierstrassFunction x) /
            helperForProposition_3_22_scale x N)
        Filter.atTop (nhds L) := by
  refine ⟨deriv weierstrassFunction x, ?_⟩
  have hslope :
      Filter.Tendsto
        (fun h : ℝ => h⁻¹ • (weierstrassFunction (x + h) - weierstrassFunction x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv weierstrassFunction x)) :=
    hx.hasDerivAt.tendsto_slope_zero_right
  have hslope' :
      Filter.Tendsto
        (fun h : ℝ => (weierstrassFunction (x + h) - weierstrassFunction x) / h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv weierstrassFunction x)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm] using hslope
  exact hslope'.comp (helperForProposition_3_22_scale_tendsto_nhdsWithin_zero x)
#print axioms recovered_35
alias «helperForProposition_3_22_differentiableAt_imp_tendstoAlongChosenScales» := recovered_35

theorem recovered_36 :
    ∀ x : ℝ, ¬ DifferentiableAt ℝ weierstrassFunction x := by
    intro x hx
    rcases helperForProposition_3_22_differentiableAt_imp_tendstoAlongChosenScales x hx with
      ⟨L, hL⟩
    exact helperForProposition_3_22_notTendstoAlongChosenScales x L hL
#print axioms recovered_36
alias «proposition_3_22» := recovered_36
end Section07
end Chap03



end Recovery_F_6ddf688de9dc486e54418f6d
