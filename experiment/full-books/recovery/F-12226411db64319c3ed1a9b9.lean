import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section06_part3
import ReasLib.Analysis.Calculus.Contraction
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_12226411db64319c3ed1a9b9



section Chap06
section Section06

                                                                                       
                                                                       
                                                   

lemma recovered_0
    {a b : ℝ} (f : ℝ → ℝ)
    (hcontDeriv : ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b))
    (hderiv_lt_one : ∀ x ∈ Set.Icc a b, |derivWithin f (Set.Icc a b) x| < (1 : ℝ)) :
    ∃ c0 : ℝ, c0 < 1 ∧
      ∀ x ∈ Set.Icc a b, ‖derivWithin f (Set.Icc a b) x‖ ≤ c0 := by
  by_cases hsne : (Set.Icc a b).Nonempty
  · rcases isCompact_Icc.exists_isMaxOn hsne (hcontDeriv.norm) with ⟨x0, hx0, hx0max⟩
    refine ⟨‖derivWithin f (Set.Icc a b) x0‖, ?_, ?_⟩
    · simpa [Real.norm_eq_abs] using hderiv_lt_one x0 hx0
    · intro x hx
      exact (isMaxOn_iff.mp hx0max) x hx
  · refine ⟨(1 : ℝ) / 2, by norm_num, ?_⟩
    intro x hx
    have hEmpty : Set.Icc a b = ∅ := Set.not_nonempty_iff_eq_empty.mp hsne
    have hFalse : False := by
      simp [hEmpty] at hx
    exact False.elim hFalse

/-  Helper for Proposition 6.13(2): from a strict upper bound `c0 < 1` on
`‖derivWithin f (Icc a b) x‖`, build a positive contraction constant `c ∈ (0,1)`. -/

#print axioms recovered_0
alias «helperForProposition_6_13_2_uniformDerivWithinNormUpperBound» := recovered_0

lemma recovered_1
    {a b : ℝ} (f : ℝ → ℝ) {c0 : ℝ}
    (hc0_lt_one : c0 < 1)
    (hbound : ∀ x ∈ Set.Icc a b, ‖derivWithin f (Set.Icc a b) x‖ ≤ c0) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ x ∈ Set.Icc a b, ‖derivWithin f (Set.Icc a b) x‖ ≤ c := by
  refine ⟨max c0 ((1 : ℝ) / 2), ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 : ℝ) / 2) (le_max_right c0 ((1 : ℝ) / 2))
  · exact max_lt hc0_lt_one (by norm_num : ((1 : ℝ) / 2) < 1)
  · intro x hx
    exact le_trans (hbound x hx) (le_max_left c0 ((1 : ℝ) / 2))

/-  Helper for Proposition 6.13(2): a uniform bound on `‖derivWithin f (Icc a b) x‖`
implies the Lipschitz estimate `|f x - f y| ≤ c * |x - y|` on `Icc a b`. -/

#print axioms recovered_1
alias «helperForProposition_6_13_2_positiveContractionConstant» := recovered_1

lemma recovered_2
    {a b : ℝ} (f : ℝ → ℝ)
    (hdiff : DifferentiableOn ℝ f (Set.Icc a b))
    {c : ℝ}
    (hderiv_le : ∀ z ∈ Set.Icc a b, ‖derivWithin f (Set.Icc a b) z‖ ≤ c) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ c * |x - y| := by
  intro x hx y hy
  have hnorm : ‖f x - f y‖ ≤ c * ‖x - y‖ := by
    simpa using
      (Convex.norm_image_sub_le_of_norm_derivWithin_le
        (f := f) (s := Set.Icc a b) (x := y) (y := x)
        hdiff hderiv_le (convex_Icc a b) hy hx)
  simpa [Real.norm_eq_abs] using hnorm

/-  Proposition 6.13(2): if `f : [a,b] → [a,b]` is differentiable, `f'` is continuous on
`[a,b]`, and `|f'(x)| < 1` for all `x ∈ [a,b]`, then there exists `c ∈ (0,1)` such that
`|f(x) - f(y)| ≤ c * |x - y|` for all `x,y ∈ [a,b]`. In particular, the induced self-map
of `[a,b]` is a strict contraction for the metric `d(x,y) = |x - y|`. -/

#print axioms recovered_2
alias «helperForProposition_6_13_2_absDifferenceBoundFromDerivWithinBound» := recovered_2

theorem recovered_3
    {a b : ℝ} (f : ℝ → ℝ)
    (_hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Icc a b))
    (hcontDeriv : ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b))
    (hderiv_lt_one : ∀ x ∈ Set.Icc a b, |derivWithin f (Set.Icc a b) x| < (1 : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ c * |x - y| := by
  first
  | exact _root_.deriv_strict_bound_on_interval_implies_strict_contraction
  | exact _root_.deriv_strict_bound_on_interval_implies_strict_contraction (a := a) (b := b) (f := f) (_hmaps := _hmaps) (hdiff := hdiff) (hcontDeriv := hcontDeriv) (hderiv_lt_one := hderiv_lt_one)
  | solve | apply _root_.deriv_strict_bound_on_interval_implies_strict_contraction <;> assumption
  | solve | symm; apply _root_.deriv_strict_bound_on_interval_implies_strict_contraction <;> assumption

#print axioms recovered_3
alias «deriv_strict_bound_on_interval_implies_strict_contraction» := recovered_3
end Section06
end Chap06



end Recovery_F_12226411db64319c3ed1a9b9
