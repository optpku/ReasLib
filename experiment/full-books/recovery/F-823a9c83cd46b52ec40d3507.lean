import Lean
import Mathlib
import Analysis2_Tao_2022.Chap05.section01
import ReasLib.Analysis.SpecialFunctions.SquareWave
import ReasLib.Topology.Periodic
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_823a9c83cd46b52ec40d3507



section Chap05
section Section01

                                                                               
                                               

def recovered_0 (L : ℝ) (f : ℝ → ℂ) : Prop :=
  0 < L ∧ Function.Periodic f L

                                                  
                                                                 
                                     

example : @recovered_0 = (by first | exact @_root_.IsPeriodicWithPeriod | (apply _root_.IsPeriodicWithPeriod <;> assumption) | (intros; apply _root_.IsPeriodicWithPeriod <;> assumption)) := rfl
#print axioms recovered_0
abbrev IsPeriodicWithPeriod (L : ℝ) (f : ℝ → ℂ) : Prop :=
  0 < L ∧ Function.Periodic f L

                                                  
                                                                 
                                     

def recovered_1 (f : ℝ → ℂ) : Prop :=
  Function.Periodic f 1

                                                                              

example : @recovered_1 = (by first | exact @_root_.IsZPeriodic | (apply _root_.IsZPeriodic <;> assumption) | (intros; apply _root_.IsZPeriodic <;> assumption)) := rfl
#print axioms recovered_1
abbrev IsZPeriodic (f : ℝ → ℂ) : Prop :=
  Function.Periodic f 1

                                                                              

abbrev recovered_2 (L : ℝ) (f : ℝ → ℂ) : Prop :=
  IsPeriodicWithPeriod L f

                                                                                         
                                             

example : @recovered_2 = (by first | exact @_root_.IsLZPeriodic | (apply _root_.IsLZPeriodic <;> assumption) | (intros; apply _root_.IsLZPeriodic <;> assumption)) := rfl
#print axioms recovered_2
abbrev IsLZPeriodic (L : ℝ) (f : ℝ → ℂ) : Prop :=
  IsPeriodicWithPeriod L f

                                                                                         
                                             

noncomputable def recovered_3 (x : ℝ) : ℤ :=
  Int.floor x

                                                                  

example : @recovered_3 = (by first | exact @_root_.Int.floor | (apply _root_.Int.floor <;> assumption) | (intros; apply _root_.Int.floor <;> assumption)) := rfl
#print axioms recovered_3
noncomputable abbrev integerPart (x : ℝ) : ℤ :=
  Int.floor x

                                                                  

noncomputable def recovered_4 (x : ℝ) : ℝ :=
  x - (integerPart x : ℝ)

                                                                                                   
                                  

example : @recovered_4 = (by first | exact @_root_.Int.fract | (apply _root_.Int.fract <;> assumption) | (intros; apply _root_.Int.fract <;> assumption)) := rfl
#print axioms recovered_4
noncomputable abbrev fractionalPart (x : ℝ) : ℝ :=
  x - (integerPart x : ℝ)

                                                                                                   
                                  

lemma recovered_5
    {g : ℝ → ℝ} {T : ℝ} (hg : Function.Periodic g T) :
    Function.Periodic (fun x : ℝ => (g x : ℂ)) T := by
  exact hg.comp (fun x : ℝ => (x : ℂ))

#print axioms recovered_5
alias «helperForExample_5_1_2_realToComplex_periodic» := recovered_5

lemma recovered_6 :
    Function.Periodic (fun x : ℝ => (Real.sin x : ℂ)) (2 * Real.pi) ∧
    Function.Periodic (fun x : ℝ => (Real.cos x : ℂ)) (2 * Real.pi) ∧
    Function.Periodic (fun x : ℝ => Complex.exp (x * Complex.I)) (2 * Real.pi) := by
  constructor
  · exact helperForExample_5_1_2_realToComplex_periodic Real.sin_periodic
  constructor
  · exact helperForExample_5_1_2_realToComplex_periodic Real.cos_periodic
  · intro x
    have hExp := Complex.exp_mul_I_periodic (x : ℂ)
    simpa using hExp
#print axioms recovered_6
alias «helperForExample_5_1_2_base_periodic_trig_exp» := recovered_6

lemma recovered_7
    {f : ℝ → ℂ} {L : ℝ} (hf : Function.Periodic f L) :
    ∀ k : ℤ, Function.Periodic f (L * (k : ℝ)) := by
  intro k
  simpa [mul_comm] using (hf.int_mul k)

/-  Helper for Example 5.1.2: the identity map `x ↦ x` (viewed as `ℝ → ℂ`) is not periodic with
any positive period. -/

#print axioms recovered_7
alias «helperForExample_5_1_2_periodic_mul_int_right» := recovered_7

lemma recovered_8 :
    ¬ ∃ L : ℝ, IsPeriodicWithPeriod L (fun x : ℝ => (x : ℂ)) := by
  intro h
  rcases h with ⟨L, hL⟩
  rcases hL with ⟨hLpos, hper⟩
  have hNotInj : ¬ Function.Injective (fun x : ℝ => (x : ℂ)) :=
    Function.Periodic.not_injective hper (ne_of_gt hLpos)
  exact hNotInj Complex.ofReal_injective

/-  Helper for Example 5.1.2: the constant function `1` is periodic with every positive period. -/

#print axioms recovered_8
alias «helperForExample_5_1_2_identity_not_periodic_with_positive_period» := recovered_8

lemma recovered_9
    (L : ℝ) (hL : 0 < L) : IsPeriodicWithPeriod L (fun _ : ℝ => (1 : ℂ)) := by
  refine ⟨hL, ?_⟩
  intro x
  rfl

/-  Example 5.1.2: sin x, cos x, and exp(ix) are 2π-periodic, hence periodic with period 2πk for
every integer k; the identity function is not periodic with positive period, while the constant
function 1 is L-periodic for every L > 0. -/

#print axioms recovered_9
alias «helperForExample_5_1_2_constant_one_isPeriodicWithPeriod» := recovered_9

theorem recovered_10 :
    IsPeriodicWithPeriod (2 * Real.pi) (fun x : ℝ => (Real.sin x : ℂ)) ∧
    IsPeriodicWithPeriod (2 * Real.pi) (fun x : ℝ => (Real.cos x : ℂ)) ∧
    IsPeriodicWithPeriod (2 * Real.pi) (fun x : ℝ => Complex.exp (x * Complex.I)) ∧
    (∀ k : ℤ, Function.Periodic (fun x : ℝ => (Real.sin x : ℂ)) ((2 * Real.pi) * (k : ℝ))) ∧
    (∀ k : ℤ, Function.Periodic (fun x : ℝ => (Real.cos x : ℂ)) ((2 * Real.pi) * (k : ℝ))) ∧
    (∀ k : ℤ, Function.Periodic (fun x : ℝ => Complex.exp (x * Complex.I)) ((2 * Real.pi) * (k : ℝ))) ∧
    (¬ ∃ L : ℝ, IsPeriodicWithPeriod L (fun x : ℝ => (x : ℂ))) ∧
    (∀ L : ℝ, 0 < L → IsPeriodicWithPeriod L (fun _ : ℝ => (1 : ℂ))) := by
  first
  | exact _root_.periodicity_examples_basic
  | solve | apply _root_.periodicity_examples_basic <;> assumption
  | solve | symm; apply _root_.periodicity_examples_basic <;> assumption

#print axioms recovered_10
alias «periodicity_examples_basic» := recovered_10

lemma recovered_11
    {L : ℝ} {f : ℝ → ℂ} (hLper : Function.Periodic f L) :
    ∀ x : ℝ, ∀ k : ℤ, f (x + (k : ℝ) * L) = f x := by
  intro x k
  have hIntPer : Function.Periodic f ((k : ℝ) * L) := by
    simpa [mul_comm] using hLper.int_mul k
  exact hIntPer x

/-  Helper for Corollary 5.1.1: `IsPeriodicWithPeriod` implies integer-shift invariance by `L`. -/

#print axioms recovered_11
alias «helperForCorollary_5_1_1_intShift_ofPeriodic» := recovered_11

lemma recovered_12
    {L : ℝ} {f : ℝ → ℂ} (hIsPer : IsPeriodicWithPeriod L f) :
    ∀ x : ℝ, ∀ k : ℤ, f (x + (k : ℝ) * L) = f x := by
  rcases hIsPer with ⟨_, hLper⟩
  exact helperForCorollary_5_1_1_intShift_ofPeriodic hLper

/-  Helper for Corollary 5.1.1: specialization to unit period gives `k`-shift invariance. -/

#print axioms recovered_12
alias «helperForCorollary_5_1_1_intShift_ofIsPeriodicWithPeriod» := recovered_12

lemma recovered_13
    {f : ℝ → ℂ} (hIsPer1 : IsPeriodicWithPeriod 1 f) :
    ∀ x : ℝ, ∀ k : ℤ, f (x + (k : ℝ)) = f x := by
  intro x k
  simpa [mul_one] using helperForCorollary_5_1_1_intShift_ofIsPeriodicWithPeriod hIsPer1 x k

/-  Corollary 5.1.1 (kL-shift invariance): If f : ℝ → ℂ is L-periodic, then
f (x + kL) = f x for all x : ℝ and k : ℤ. In particular, if f is 1-periodic,
then f (x + k) = f x for all k : ℤ. -/

#print axioms recovered_13
alias «helperForCorollary_5_1_1_unitPeriodSpecialization» := recovered_13

theorem recovered_14 :
    (∀ {L : ℝ} {f : ℝ → ℂ}, IsPeriodicWithPeriod L f →
      ∀ x : ℝ, ∀ k : ℤ, f (x + (k : ℝ) * L) = f x) ∧
    (∀ {f : ℝ → ℂ}, IsPeriodicWithPeriod 1 f →
      ∀ x : ℝ, ∀ k : ℤ, f (x + (k : ℝ)) = f x) := by
  first
  | exact _root_.periodic_integer_shift_invariance
  | solve | apply _root_.periodic_integer_shift_invariance <;> assumption
  | solve | symm; apply _root_.periodic_integer_shift_invariance <;> assumption

#print axioms recovered_14
alias «periodic_integer_shift_invariance» := recovered_14

noncomputable def recovered_15 : ℝ → ℂ :=
  fun x => if x - (Int.floor x : ℝ) < (1 / 2 : ℝ) then (1 : ℂ) else 0

                                                                                   
                                                                                       
                               

example : @recovered_15 = (by first | exact @_root_.Complex.squareWave | (apply _root_.Complex.squareWave <;> assumption) | (intros; apply _root_.Complex.squareWave <;> assumption)) := rfl
#print axioms recovered_15
noncomputable abbrev squareWave : ℝ → ℂ :=
  fun x => if x - (Int.floor x : ℝ) < (1 / 2 : ℝ) then (1 : ℂ) else 0

                                                                                   
                                                                                       
                               

theorem recovered_16 (n : ℤ) :
    IsZPeriodic (fun x : ℝ => (Real.cos (2 * Real.pi * (n : ℝ) * x) : ℂ)) ∧
    IsZPeriodic (fun x : ℝ => (Real.sin (2 * Real.pi * (n : ℝ) * x) : ℂ)) ∧
    IsZPeriodic (fun x : ℝ => Complex.exp (2 * Real.pi * (n : ℝ) * x * Complex.I)) ∧
    IsZPeriodic squareWave := by
  rcases helperForExample_5_1_2_base_periodic_trig_exp with ⟨hSinBase, hCosBase, hExpBase⟩
  have hCosIntMul :
      Function.Periodic (fun t : ℝ => (Real.cos t : ℂ)) ((n : ℝ) * (2 * Real.pi)) := by
    simpa [mul_comm] using hCosBase.int_mul n
  have hSinIntMul :
      Function.Periodic (fun t : ℝ => (Real.sin t : ℂ)) ((n : ℝ) * (2 * Real.pi)) := by
    simpa [mul_comm] using hSinBase.int_mul n
  have hExpIntMul :
      Function.Periodic (fun t : ℝ => Complex.exp (t * Complex.I)) ((n : ℝ) * (2 * Real.pi)) := by
    simpa [mul_comm] using hExpBase.int_mul n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have hArg :
        2 * Real.pi * (n : ℝ) * (x + 1) =
          (2 * Real.pi * (n : ℝ) * x) + ((n : ℝ) * (2 * Real.pi)) := by
      ring
    calc
      (Real.cos (2 * Real.pi * (n : ℝ) * (x + 1)) : ℂ)
          = (Real.cos ((2 * Real.pi * (n : ℝ) * x) + ((n : ℝ) * (2 * Real.pi))) : ℂ) := by
              rw [hArg]
      _ = (Real.cos (2 * Real.pi * (n : ℝ) * x) : ℂ) := by
            exact hCosIntMul (2 * Real.pi * (n : ℝ) * x)
  · intro x
    have hArg :
        2 * Real.pi * (n : ℝ) * (x + 1) =
          (2 * Real.pi * (n : ℝ) * x) + ((n : ℝ) * (2 * Real.pi)) := by
      ring
    calc
      (Real.sin (2 * Real.pi * (n : ℝ) * (x + 1)) : ℂ)
          = (Real.sin ((2 * Real.pi * (n : ℝ) * x) + ((n : ℝ) * (2 * Real.pi))) : ℂ) := by
              rw [hArg]
      _ = (Real.sin (2 * Real.pi * (n : ℝ) * x) : ℂ) := by
            exact hSinIntMul (2 * Real.pi * (n : ℝ) * x)
  · intro x
    simpa [mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using
      (hExpIntMul (2 * Real.pi * (n : ℝ) * x))
  · intro x
    have hFloorCast : (Int.floor (x + 1) : ℝ) = (Int.floor x : ℝ) + 1 := by
      simp [Int.cast_add, Int.floor_add_one]
    unfold squareWave
    rw [hFloorCast]
    have hFrac : x + 1 - ((Int.floor x : ℝ) + 1) = x - (Int.floor x : ℝ) := by
      ring
    rw [hFrac]

/-  Helper for Lemma 5.1.5a: a continuous `ℤ`-periodic function has bounded range. -/

#print axioms recovered_16
alias «zPeriodic_trig_modes_and_squareWave» := recovered_16

lemma recovered_17
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_per : IsZPeriodic f) :
    Bornology.IsBounded (Set.range f) := by
  exact Function.Periodic.isBounded_of_continuous hf_per one_ne_zero hf_cont

/-  Helper for Lemma 5.1.5a: bounded range gives a uniform bound on values. -/

#print axioms recovered_17
alias «helperForLemma_5_1_5a_boundedRange_of_continuous_periodic» := recovered_17

lemma recovered_18
    {f : ℝ → ℂ} (hbounded : Bornology.IsBounded (Set.range f)) :
    ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C := by
  rcases hbounded.exists_norm_le with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x
  have hx : f x ∈ Set.range f := ⟨x, rfl⟩
  exact hC (f x) hx

/-  Lemma 5.1.5a (Basic properties of `C(ℝ/ℤ;ℂ)` (a), Boundedness): if
`f : ℝ → ℂ` is continuous and `ℤ`-periodic, then `f` is bounded. -/

#print axioms recovered_18
alias «helperForLemma_5_1_5a_exists_uniform_norm_bound_of_boundedRange» := recovered_18

lemma recovered_19
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_per : IsZPeriodic f) :
    ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C := by
  first
  | exact _root_.isZPeriodic_continuous_bounded
  | exact _root_.isZPeriodic_continuous_bounded (f := f) (hf_cont := hf_cont) (hf_per := hf_per)
  | solve | apply _root_.isZPeriodic_continuous_bounded <;> assumption
  | solve | symm; apply _root_.isZPeriodic_continuous_bounded <;> assumption

#print axioms recovered_19
alias «isZPeriodic_continuous_bounded» := recovered_19

lemma recovered_20
    {f g : ℝ → ℂ} (hf : Continuous f ∧ IsZPeriodic f) (hg : Continuous g ∧ IsZPeriodic g) :
    Continuous (f + g) ∧ IsZPeriodic (f + g) := by
  rcases hf with ⟨hf_cont, hf_per⟩
  rcases hg with ⟨hg_cont, hg_per⟩
  constructor
  · exact hf_cont.add hg_cont
  · simpa [IsZPeriodic] using hf_per.add hg_per
#print axioms recovered_20
alias «helperForLemma_5_1_5b_add_closed» := recovered_20

lemma recovered_21
    {f g : ℝ → ℂ} (hf : Continuous f ∧ IsZPeriodic f) (hg : Continuous g ∧ IsZPeriodic g) :
    Continuous (f - g) ∧ IsZPeriodic (f - g) := by
  rcases hf with ⟨hf_cont, hf_per⟩
  rcases hg with ⟨hg_cont, hg_per⟩
  constructor
  · exact hf_cont.sub hg_cont
  · simpa [IsZPeriodic] using hf_per.sub hg_per
#print axioms recovered_21
alias «helperForLemma_5_1_5b_sub_closed» := recovered_21

lemma recovered_22
    {f g : ℝ → ℂ} (hf : Continuous f ∧ IsZPeriodic f) (hg : Continuous g ∧ IsZPeriodic g) :
    Continuous (f * g) ∧ IsZPeriodic (f * g) := by
  rcases hf with ⟨hf_cont, hf_per⟩
  rcases hg with ⟨hg_cont, hg_per⟩
  constructor
  · exact hf_cont.mul hg_cont
  · simpa [IsZPeriodic] using hf_per.mul hg_per
#print axioms recovered_22
alias «helperForLemma_5_1_5b_mul_closed» := recovered_22

lemma recovered_23
    {f : ℝ → ℂ} (c : ℂ) (hf : Continuous f ∧ IsZPeriodic f) :
    Continuous (c • f) ∧ IsZPeriodic (c • f) := by
  rcases hf with ⟨hf_cont, hf_per⟩
  constructor
  · exact hf_cont.const_smul c
  · simpa [IsZPeriodic] using hf_per.smul c
#print axioms recovered_23
alias «helperForLemma_5_1_5b_smul_closed» := recovered_23

lemma recovered_24
    {f g : ℝ → ℂ} (hf : Continuous f ∧ IsZPeriodic f) (hg : Continuous g ∧ IsZPeriodic g)
    (c : ℂ) :
    (Continuous (f + g) ∧ IsZPeriodic (f + g)) ∧
    (Continuous (f - g) ∧ IsZPeriodic (f - g)) ∧
    (Continuous (f * g) ∧ IsZPeriodic (f * g)) ∧
    (Continuous (c • f) ∧ IsZPeriodic (c • f)) := by
  first
  | exact _root_.isZPeriodic_continuous_add_sub_mul_smul
  | exact _root_.isZPeriodic_continuous_add_sub_mul_smul (f := f) (g := g) (hf := hf) (hg := hg) (c := c)
  | solve | apply _root_.isZPeriodic_continuous_add_sub_mul_smul <;> assumption
  | solve | symm; apply _root_.isZPeriodic_continuous_add_sub_mul_smul <;> assumption

#print axioms recovered_24
alias «isZPeriodic_continuous_add_sub_mul_smul» := recovered_24

lemma recovered_25
    {f : ℝ → ℂ} {u : ℕ → ℝ → ℂ}
    (hlim : TendstoUniformly u f Filter.atTop)
    (hcont : ∀ n : ℕ, Continuous (u n)) :
    Continuous f := by
  exact hlim.continuous (Filter.Frequently.of_forall hcont)

/-  Helper for Lemma 5.1.5c: periodicity of each approximant gives eventual equality
of shifted evaluation sequences. -/

#print axioms recovered_25
alias «helperForLemma_5_1_5c_continuous_of_uniform_limit» := recovered_25

lemma recovered_26
    {u : ℕ → ℝ → ℂ}
    (hper : ∀ n : ℕ, IsZPeriodic (u n))
    (x : ℝ) :
    (fun n : ℕ => u n (x + 1)) =ᶠ[Filter.atTop] (fun n : ℕ => u n x) := by
  refine Filter.Eventually.of_forall ?_
  intro n
  simpa [IsZPeriodic] using (hper n x)
#print axioms recovered_26
alias «helperForLemma_5_1_5c_eventuallyEq_shifted_sequence» := recovered_26

lemma recovered_27
    {f : ℝ → ℂ} {u : ℕ → ℝ → ℂ}
    (hlim : TendstoUniformly u f Filter.atTop)
    (hper : ∀ n : ℕ, IsZPeriodic (u n))
    (x : ℝ) :
    f (x + 1) = f x := by
  have hTendstoShift :
      Filter.Tendsto (fun n : ℕ => u n (x + 1)) Filter.atTop (nhds (f (x + 1))) :=
    hlim.tendsto_at (x + 1)
  have hTendstoBase :
      Filter.Tendsto (fun n : ℕ => u n x) Filter.atTop (nhds (f x)) :=
    hlim.tendsto_at x
  have hEventuallyEq :
      (fun n : ℕ => u n (x + 1)) =ᶠ[Filter.atTop] (fun n : ℕ => u n x) :=
    helperForLemma_5_1_5c_eventuallyEq_shifted_sequence hper x
  exact tendsto_nhds_unique_of_eventuallyEq hTendstoShift hTendstoBase hEventuallyEq
#print axioms recovered_27
alias «helperForLemma_5_1_5c_shift_eq_of_uniform_limit» := recovered_27

lemma recovered_28
    {f : ℝ → ℂ} {u : ℕ → ℝ → ℂ}
    (hlim : TendstoUniformly u f Filter.atTop)
    (hper : ∀ n : ℕ, IsZPeriodic (u n)) :
    IsZPeriodic f := by
  intro x
  exact helperForLemma_5_1_5c_shift_eq_of_uniform_limit hlim hper x

/-  Lemma 5.1.5c (Basic properties of C(ℝ/ℤ;ℂ) (c), closure under uniform limits):
if (fₙ) is a sequence of continuous ℤ-periodic functions converging uniformly to f,
then f is continuous and ℤ-periodic. -/

#print axioms recovered_28
alias «helperForLemma_5_1_5c_isZPeriodic_of_uniform_limit» := recovered_28

lemma recovered_29
    {f : ℝ → ℂ} {u : ℕ → ℝ → ℂ}
    (hcont : ∀ n : ℕ, Continuous (u n))
    (hper : ∀ n : ℕ, IsZPeriodic (u n))
    (hlim : TendstoUniformly u f Filter.atTop) :
    Continuous f ∧ IsZPeriodic f := by
  first
  | exact _root_.isZPeriodic_continuous_of_tendstoUniformly
  | exact _root_.isZPeriodic_continuous_of_tendstoUniformly (f := f) (u := u) (hcont := hcont) (hper := hper) (hlim := hlim)
  | solve | apply _root_.isZPeriodic_continuous_of_tendstoUniformly <;> assumption
  | solve | symm; apply _root_.isZPeriodic_continuous_of_tendstoUniformly <;> assumption

#print axioms recovered_29
alias «isZPeriodic_continuous_of_tendstoUniformly» := recovered_29
end Section01
end Chap05



end Recovery_F_823a9c83cd46b52ec40d3507
