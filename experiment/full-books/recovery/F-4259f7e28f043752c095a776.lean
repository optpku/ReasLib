import Lean
import Mathlib
import Analysis2_Tao_2022.Chap05.section03
import Mathlib.Analysis.Fourier.AddCircle
import ReasLib.Analysis.Fourier.AddCircle
import ReasLib.Analysis.InnerProductSpace.Orthonormal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4259f7e28f043752c095a776




section Chap05
section Section03

                                                                                      

lemma recovered_0 (n : ℤ) :
    Continuous (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) ∧
      Function.Periodic (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) 1 := by
  first
  | exact _root_.AddCircle.continuous_periodic_fourier_exp
  | exact _root_.AddCircle.continuous_periodic_fourier_exp (n := n)
  | solve | apply _root_.AddCircle.continuous_periodic_fourier_exp <;> assumption
  | solve | symm; apply _root_.AddCircle.continuous_periodic_fourier_exp <;> assumption

#print axioms recovered_0
alias «fourierCharacter_formula_continuous_periodic» := recovered_0

noncomputable def recovered_1 (n : ℤ) :
    C(AddCircle (1 : ℝ), ℂ) :=
  fourier (T := (1 : ℝ)) n

                                                  

example : @recovered_1 = (by first | exact @_root_.fourierCharacter | (apply _root_.fourierCharacter <;> assumption) | (intros; apply _root_.fourierCharacter <;> assumption)) := rfl
#print axioms recovered_1
noncomputable abbrev fourierCharacter (n : ℤ) :
    C(AddCircle (1 : ℝ), ℂ) :=
  fourier (T := (1 : ℝ)) n

                                                  

lemma recovered_2 (n : ℤ) (x : ℝ) :
    fourierCharacter n (x : AddCircle (1 : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
  first
  | exact _root_.fourierCharacter_apply
  | exact _root_.fourierCharacter_apply (n := n) (x := x)
  | solve | apply _root_.fourierCharacter_apply <;> assumption
  | solve | symm; apply _root_.fourierCharacter_apply <;> assumption

#print axioms recovered_2
alias «fourierCharacter_apply» := recovered_2

lemma recovered_3 (n m : ℤ) :
    (inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n) (fourierLp (T := (1 : ℝ)) (p := 2) m) =
      (if n = m then (1 : ℂ) else 0)) ∧
    ‖fourierLp (T := (1 : ℝ)) (p := 2) n‖ = (1 : ℝ) := by
  have hOrtho : Orthonormal ℂ (fourierLp (T := (1 : ℝ)) (p := 2)) :=
    orthonormal_fourier (T := (1 : ℝ))
  constructor
  · exact (orthonormal_iff_ite.mp hOrtho) n m
  · exact hOrtho.norm_eq_one n
#print axioms recovered_3
alias «fourierCharacter_orthonormal_system» := recovered_3

def recovered_4 (f : C(AddCircle (1 : ℝ), ℂ)) : Prop :=
  ∃ N : ℕ, ∃ c : ℤ → ℂ,
    f = Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun n => c n • fourierCharacter n)

                                                                                  

example : @recovered_4 = (by first | exact @_root_.IsTrigonometricPolynomial | (apply _root_.IsTrigonometricPolynomial <;> assumption) | (intros; apply _root_.IsTrigonometricPolynomial <;> assumption)) := rfl
#print axioms recovered_4
abbrev IsTrigonometricPolynomial (f : C(AddCircle (1 : ℝ), ℂ)) : Prop :=
  ∃ N : ℕ, ∃ c : ℤ → ℂ,
    f = Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun n => c n • fourierCharacter n)

                                                                                  

lemma recovered_5
    (s : Finset ℤ) (c : ℤ → ℂ) {n : ℤ} (hn : n ∈ s) :
    inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n)
      (Finset.sum s (fun k => c k • fourierLp (T := (1 : ℝ)) (p := 2) k)) = c n := by
  have hOrtho : Orthonormal ℂ (fourierLp (T := (1 : ℝ)) (p := 2)) :=
    orthonormal_fourier (T := (1 : ℝ))
  simpa using hOrtho.inner_right_sum c hn
#print axioms recovered_5
alias «helperForCorollary_5_3_6_inner_on_support» := recovered_5

lemma recovered_6
    (s : Finset ℤ) (c : ℤ → ℂ) {n : ℤ} (hn : n ∉ s) :
    inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n)
      (Finset.sum s (fun k => c k • fourierLp (T := (1 : ℝ)) (p := 2) k)) = 0 := by
  have hOrtho : Orthonormal ℂ (fourierLp (T := (1 : ℝ)) (p := 2)) :=
    orthonormal_fourier (T := (1 : ℝ))
  have hOrthoIte := orthonormal_iff_ite.mp hOrtho
  classical
  calc
    inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n)
        (Finset.sum s (fun k => c k • fourierLp (T := (1 : ℝ)) (p := 2) k))
        = Finset.sum s
            (fun k => c k *
              inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n)
                (fourierLp (T := (1 : ℝ)) (p := 2) k)) := by
          simp [inner_sum, inner_smul_right]
    _ = Finset.sum s (fun k => c k * (if n = k then (1 : ℂ) else 0)) := by
          simp [hOrthoIte]
    _ = 0 := by
          refine Finset.sum_eq_zero ?_
          intro k hk
          by_cases hnk : n = k
          · exfalso
            exact hn (hnk ▸ hk)
          · simp [hnk]
#print axioms recovered_6
alias «helperForCorollary_5_3_6_inner_off_support» := recovered_6

lemma recovered_7
    (s : Finset ℤ) (c : ℤ → ℂ) :
    ‖Finset.sum s (fun k => c k • fourierLp (T := (1 : ℝ)) (p := 2) k)‖ ^ (2 : ℕ) =
      Finset.sum s (fun k => ‖c k‖ ^ (2 : ℕ)) := by
  let f := Finset.sum s (fun k => c k • fourierLp (T := (1 : ℝ)) (p := 2) k)
  have hOrtho : Orthonormal ℂ (fourierLp (T := (1 : ℝ)) (p := 2)) :=
    orthonormal_fourier (T := (1 : ℝ))
  have hInner :
      inner ℂ f f = Finset.sum s (fun k => (starRingEnd ℂ) (c k) * c k) := by
    simpa [f] using hOrtho.inner_sum c c s
  have hReal : ‖f‖ ^ (2 : ℕ) = Finset.sum s (fun k => ‖c k‖ ^ (2 : ℕ)) := by
    calc
      ‖f‖ ^ (2 : ℕ) = Complex.re (inner ℂ f f) := by
        simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) f)
      _ = Complex.re (Finset.sum s (fun k => (starRingEnd ℂ) (c k) * c k)) := by
        rw [hInner]
      _ = Finset.sum s (fun k => ‖c k‖ ^ (2 : ℕ)) := by
        simp [RCLike.conj_mul, pow_two]
  simpa [f] using hReal
#print axioms recovered_7
alias «helperForCorollary_5_3_6_normSq_finite_sum» := recovered_7

theorem recovered_8 (N : ℕ) (c : ℤ → ℂ) :
    let f :=
      Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun n => c n • fourierLp (T := (1 : ℝ)) (p := 2) n)
    (∀ n : ℤ,
      n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) →
        inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n) f = c n) ∧
    (∀ n : ℤ,
      n ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) →
        inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n) f = 0) ∧
    ‖f‖ ^ (2 : ℕ) =
      Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun n => ‖c n‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.trigonometricPolynomial_fourierCoefficients_and_normSq
  | exact _root_.trigonometricPolynomial_fourierCoefficients_and_normSq (N := N) (c := c)
  | solve | apply _root_.trigonometricPolynomial_fourierCoefficients_and_normSq <;> assumption
  | solve | symm; apply _root_.trigonometricPolynomial_fourierCoefficients_and_normSq <;> assumption

#print axioms recovered_8
alias «trigonometricPolynomial_fourierCoefficients_and_normSq» := recovered_8

noncomputable def recovered_9 (f : C(AddCircle (1 : ℝ), ℂ)) : ℤ → ℂ :=
  fourierCoeff f

                                                          
                       

example : @recovered_9 = (by first | exact @_root_.fourierTransform | (apply _root_.fourierTransform <;> assumption) | (intros; apply _root_.fourierTransform <;> assumption)) := rfl
#print axioms recovered_9
noncomputable abbrev fourierTransform (f : C(AddCircle (1 : ℝ), ℂ)) : ℤ → ℂ :=
  fourierCoeff f

                                                          
                       

noncomputable def recovered_10 (f : C(AddCircle (1 : ℝ), ℂ)) :
    ℤ → C(AddCircle (1 : ℝ), ℂ) :=
  fun n => (fourierTransform f n) • fourierCharacter n

                                                                                 
                                                                                        
                                                                                          
                                                                        

example : @recovered_10 = (by first | exact @_root_.ContinuousMap.fourierSeriesTerm | (apply _root_.ContinuousMap.fourierSeriesTerm <;> assumption) | (intros; apply _root_.ContinuousMap.fourierSeriesTerm <;> assumption)) := rfl
#print axioms recovered_10
noncomputable abbrev fourierSeriesOnAddCircle (f : C(AddCircle (1 : ℝ), ℂ)) :
    ℤ → C(AddCircle (1 : ℝ), ℂ) :=
  fun n => (fourierTransform f n) • fourierCharacter n

                                                                                 
                                                                                        
                                                                                          
                                                                        

def recovered_11
    (f : C(AddCircle (1 : ℝ), ℂ)) : Prop :=
    (fourierSeriesOnAddCircle f =
      fun n : ℤ => (fourierTransform f n) • fourierCharacter n) ∧
    (IsTrigonometricPolynomial f →
      ∃ s : Finset ℤ,
        (∀ n : ℤ, n ∉ s → fourierTransform f n = 0) ∧
        f = Finset.sum s (fun n => fourierSeriesOnAddCircle f n)) ∧
    (IsTrigonometricPolynomial f →
      ∃ s : Finset ℤ,
        (∀ n : ℤ, n ∉ s → fourierTransform f n = 0) ∧
        (∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ (2 : ℕ)
          ∂(AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (1 : ℝ)))) =
          Finset.sum s (fun n => ‖fourierTransform f n‖ ^ (2 : ℕ)))

                                                                              

example : @recovered_11 = (by first | exact @_root_.fourierSeries_inversion_plancherel_onAddCircle | (apply _root_.fourierSeries_inversion_plancherel_onAddCircle <;> assumption) | (intros; apply _root_.fourierSeries_inversion_plancherel_onAddCircle <;> assumption)) := rfl
#print axioms recovered_11
abbrev fourierSeries_inversion_plancherel_onAddCircle
    (f : C(AddCircle (1 : ℝ), ℂ)) : Prop :=
    (fourierSeriesOnAddCircle f =
      fun n : ℤ => (fourierTransform f n) • fourierCharacter n) ∧
    (IsTrigonometricPolynomial f →
      ∃ s : Finset ℤ,
        (∀ n : ℤ, n ∉ s → fourierTransform f n = 0) ∧
        f = Finset.sum s (fun n => fourierSeriesOnAddCircle f n)) ∧
    (IsTrigonometricPolynomial f →
      ∃ s : Finset ℤ,
        (∀ n : ℤ, n ∉ s → fourierTransform f n = 0) ∧
        (∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ (2 : ℕ)
          ∂(AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (1 : ℝ)))) =
          Finset.sum s (fun n => ‖fourierTransform f n‖ ^ (2 : ℕ)))

                                                                              

lemma recovered_12
    (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ) :
    fourierTransform f n =
      inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n)
        (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) := by
  first
  | exact _root_.ContinuousMap.fourierCoeff_eq_inner_fourierLp_toLp
  | exact _root_.ContinuousMap.fourierCoeff_eq_inner_fourierLp_toLp (f := f) (n := n)
  | solve | apply _root_.ContinuousMap.fourierCoeff_eq_inner_fourierLp_toLp <;> assumption
  | solve | symm; apply _root_.ContinuousMap.fourierCoeff_eq_inner_fourierLp_toLp <;> assumption

#print axioms recovered_12
alias «fourierTransform_eq_inner_fourierLp_toLp» := recovered_12

theorem recovered_13
    (f : C(AddCircle (1 : ℝ), ℂ)) (hf : IsTrigonometricPolynomial f) :
    ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∉ s → fourierTransform f n = 0) ∧
      f = Finset.sum s (fun n => fourierSeriesOnAddCircle f n) := by
  rcases hf with ⟨N, c, hrepr⟩
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hreprLp :
      ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f =
        Finset.sum s (fun k => c k • fourierLp (T := (1 : ℝ)) (p := 2) k) := by
    have h := congrArg (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ) hrepr
    simpa [s, fourierCharacter, map_sum] using h
  have hcoeff_on : ∀ n : ℤ, n ∈ s → fourierTransform f n = c n := by
    intro n hn
    rw [fourierTransform_eq_inner_fourierLp_toLp]
    rw [hreprLp]
    simpa using helperForCorollary_5_3_6_inner_on_support s c hn
  have hcoeff_off : ∀ n : ℤ, n ∉ s → fourierTransform f n = 0 := by
    intro n hn
    rw [fourierTransform_eq_inner_fourierLp_toLp]
    rw [hreprLp]
    simpa using helperForCorollary_5_3_6_inner_off_support s c hn
  refine ⟨s, hcoeff_off, ?_⟩
  calc
    f = Finset.sum s (fun n => c n • fourierCharacter n) := by
      simpa [s] using hrepr
    _ = Finset.sum s (fun n => fourierSeriesOnAddCircle f n) := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      simp [fourierSeriesOnAddCircle, hcoeff_on n hn]
#print axioms recovered_13
alias «trigonometricPolynomial_fourierInversion» := recovered_13

theorem recovered_14
    (f : C(AddCircle (1 : ℝ), ℂ)) (hf : IsTrigonometricPolynomial f) :
    ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∉ s → fourierTransform f n = 0) ∧
      (∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ (2 : ℕ)
        ∂(AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (1 : ℝ)))) =
        Finset.sum s (fun n => ‖fourierTransform f n‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.IsTrigonometricPolynomial.plancherel
  | exact _root_.IsTrigonometricPolynomial.plancherel (f := f) (hf := hf)
  | solve | apply _root_.IsTrigonometricPolynomial.plancherel <;> assumption
  | solve | symm; apply _root_.IsTrigonometricPolynomial.plancherel <;> assumption

#print axioms recovered_14
alias «trigonometricPolynomial_plancherel_formula» := recovered_14
end Section03
end Chap05



end Recovery_F_4259f7e28f043752c095a776
