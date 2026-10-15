import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section07
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d630b69d9a66b0bfa6ba11ee



section Chap06
section Section07

/-  Lemma 6.8: if `T : ℝ^n → ℝ^n` is a bijective linear transformation,
then its inverse map is also linear. -/

lemma recovered_0
    {n : ℕ}
    (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hT : Function.Bijective T) :
    ∃ Tinv : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ),
      (∀ x, Tinv (T x) = x) ∧ ∀ y, T (Tinv y) = y := by
  first
  | exact _root_.linear_inverse_of_bijective_linear_map
  | solve | apply _root_.linear_inverse_of_bijective_linear_map <;> assumption

#print axioms recovered_0

lemma recovered_1
    (f : ℝ → ℝ) (I : Set ℝ) (x0 : ℝ)
    (hI_open : IsOpen I)
    (hx0 : x0 ∈ I)
    (hdiff : DifferentiableOn ℝ f I) :
    HasDerivAt f (deriv f x0) x0 := by
  first
  | exact _root_.helperForTheorem_6_9_hasDerivAt_f_at_x0
  | solve | apply _root_.helperForTheorem_6_9_hasDerivAt_f_at_x0 <;> assumption

#print axioms recovered_1

lemma recovered_2
    (f g : ℝ → ℝ) (J : Set ℝ) (x0 : ℝ)
    (hJ_open : IsOpen J)
    (hy0 : f x0 ∈ J)
    (hright : Set.RightInvOn g f J) :
    ∀ᶠ y in nhds (f x0), f (g y) = y := by
  first
  | exact _root_.helperForTheorem_6_9_eventually_right_inverse_near_y0
  | solve | apply _root_.helperForTheorem_6_9_eventually_right_inverse_near_y0 <;> assumption

#print axioms recovered_2

lemma recovered_3
    (f : ℝ → ℝ) (I J : Set ℝ) (x0 : ℝ)
    (hI_open : IsOpen I)
    (hx0 : x0 ∈ I)
    (hJ_open : IsOpen J)
    (hy0 : f x0 ∈ J)
    (hdiff : DifferentiableOn ℝ f I) :
    ∃ p q : ℝ,
      p < x0 ∧ x0 < q ∧
      Set.Icc p q ⊆ I ∧ Set.MapsTo f (Set.Icc p q) J := by
  first
  | exact _root_.helperForTheorem_6_9_localIntervalWithinIAndPreimageJ
  | solve | apply _root_.helperForTheorem_6_9_localIntervalWithinIAndPreimageJ <;> assumption

#print axioms recovered_3

lemma recovered_4
    (f : ℝ → ℝ) (I : Set ℝ) (p q : ℝ)
    (hpq : p ≤ q)
    (hinj : Set.InjOn f I)
    (hIcc_subset_I : Set.Icc p q ⊆ I)
    (hdiff : DifferentiableOn ℝ f I) :
    StrictMonoOn f (Set.Icc p q) ∨ StrictAntiOn f (Set.Icc p q) := by
  first
  | exact _root_.helperForTheorem_6_9_strictOrderOnLocalInterval
  | solve | apply _root_.helperForTheorem_6_9_strictOrderOnLocalInterval <;> assumption

#print axioms recovered_4

lemma recovered_5
    (f : ℝ → ℝ) (p q x0 : ℝ)
    (hpx0 : p < x0)
    (hx0q : x0 < q)
    (hcontIcc : ContinuousOn f (Set.Icc p q))
    (horder : StrictMonoOn f (Set.Icc p q) ∨ StrictAntiOn f (Set.Icc p q)) :
    f '' Set.Icc p q ∈ nhds (f x0) := by
  first
  | exact _root_.helperForTheorem_6_9_localImageNeighborhoodAt_y0
  | solve | apply _root_.helperForTheorem_6_9_localImageNeighborhoodAt_y0 <;> assumption

#print axioms recovered_5

lemma recovered_6
    (f g : ℝ → ℝ) (I J : Set ℝ) (x0 p q : ℝ)
    (hpx0 : p < x0)
    (hx0q : x0 < q)
    (hIcc_subset_I : Set.Icc p q ⊆ I)
    (hMaps_f : Set.MapsTo f (Set.Icc p q) J)
    (hleft : ∀ ⦃x⦄, x ∈ I → f x ∈ J → g (f x) = x)
    (hright : Set.RightInvOn g f J)
    (horder : StrictMonoOn f (Set.Icc p q) ∨ StrictAntiOn f (Set.Icc p q)) :
    (MonotoneOn g (f '' Set.Icc p q) ∨ AntitoneOn g (f '' Set.Icc p q)) ∧
      g '' (f '' Set.Icc p q) ∈ nhds x0 := by
  exact _root_.helperForTheorem_6_9_orderBehaviorOf_g_on_localImage f g I J x0 p q hpx0 hx0q hIcc_subset_I hMaps_f hleft hright horder

#print axioms recovered_6

lemma recovered_7
    (f g : ℝ → ℝ) (I J : Set ℝ) (x0 : ℝ)
    (hinj : Set.InjOn f I)
    (hI_open : IsOpen I)
    (hI_interval : Convex ℝ I)
    (hx0 : x0 ∈ I)
    (hdiff : DifferentiableOn ℝ f I)
    (hJ_open : IsOpen J)
    (hy0 : f x0 ∈ J)
    (hMapsInv : Set.MapsTo g J I)
    (hleft : ∀ ⦃x⦄, x ∈ I → f x ∈ J → g (f x) = x)
    (hright : Set.RightInvOn g f J) :
    ContinuousAt g (f x0) := by
  first
  | exact _root_.helperForTheorem_6_9_continuousAt_g_at_y0
  | solve | apply _root_.helperForTheorem_6_9_continuousAt_g_at_y0 <;> assumption

#print axioms recovered_7

lemma recovered_8
    (f g : ℝ → ℝ) (I J : Set ℝ) (x0 : ℝ)
    (hinj : Set.InjOn f I)
    (hI_open : IsOpen I)
    (hI_interval : Convex ℝ I)
    (hx0 : x0 ∈ I)
    (hdiff : DifferentiableOn ℝ f I)
    (hderiv_ne : deriv f x0 ≠ 0)
    (hJ_open : IsOpen J)
    (hy0 : f x0 ∈ J)
    (hMapsInv : Set.MapsTo g J I)
    (hleft : ∀ ⦃x⦄, x ∈ I → f x ∈ J → g (f x) = x)
    (hright : Set.RightInvOn g f J) :
    HasDerivAt g (deriv f x0)⁻¹ (f x0) := by
  first
  | exact _root_.helperForTheorem_6_9_hasDerivAt_g_at_y0
  | solve | apply _root_.helperForTheorem_6_9_hasDerivAt_g_at_y0 <;> assumption

#print axioms recovered_8

theorem recovered_9
    (f g : ℝ → ℝ) (I J : Set ℝ) (x0 : ℝ)
    (hinj : Set.InjOn f I)
    (hI_open : IsOpen I)
    (hI_interval : Convex ℝ I)
    (hx0 : x0 ∈ I)
    (hdiff : DifferentiableOn ℝ f I)
    (hderiv_ne : deriv f x0 ≠ 0)
    (hJ_open : IsOpen J)
    (hJ_interval : Convex ℝ J)
    (hy0 : f x0 ∈ J)
    (hMapsInv : Set.MapsTo g J I)
    (hleft : ∀ ⦃x⦄, x ∈ I → f x ∈ J → g (f x) = x)
    (hright : Set.RightInvOn g f J) :
    DifferentiableAt ℝ g (f x0) ∧ deriv g (f x0) = 1 / deriv f x0 := by
  first
  | exact _root_.inverse_function_theorem_one_variable_6_9
  | solve | apply _root_.inverse_function_theorem_one_variable_6_9 <;> assumption

#print axioms recovered_9

def recovered_10 (f : ℝ → ℝ) (x0 : ℝ) : Prop :=
  ∃ a b c d : ℝ,
    a < x0 ∧ x0 < b ∧ c < f x0 ∧ f x0 < d ∧
    Set.BijOn f (Set.Ioo a b) (Set.Ioo c d)

/-  Theorem 6.10 (Inverse Function Theorem): let `E ⊆ ℝ^n` be open and let
`f : E → ℝ^n` be continuously differentiable on `E`. If `x₀ ∈ E` and
`f'(x₀)` is invertible (encoded by `fderiv ℝ f x₀ = f₀` for a linear equivalence `f₀`),
then there exist open sets `U ⊆ E` and `V ⊆ ℝ^n` with `x₀ ∈ U` and `f x₀ ∈ V`
such that `f` restricts to a bijection `U → V` with inverse `g : V → U`.
Moreover, `g` is differentiable at `y₀ = f x₀` and
`fderiv ℝ g y₀ = (f'(x₀))⁻¹`. -/

example : @recovered_10 = @_root_.LocallyInvertibleNear := rfl
#print axioms recovered_10

theorem recovered_11
    {n : ℕ}
    {E : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x0 : Fin n → ℝ}
    (hE_open : IsOpen E)
    (hcont : ContDiffOn ℝ 1 f E)
    (hx0 : x0 ∈ E)
    (f0 : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (hderiv : fderiv ℝ f x0 = (f0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) :
    ∃ U V : Set (Fin n → ℝ),
      IsOpen U ∧ IsOpen V ∧ x0 ∈ U ∧ U ⊆ E ∧ f x0 ∈ V ∧
      Set.BijOn f U V ∧
      ∃ g : (Fin n → ℝ) → (Fin n → ℝ),
        Set.MapsTo g V U ∧ Set.LeftInvOn g f U ∧ Set.RightInvOn g f V ∧
        DifferentiableAt ℝ g (f x0) ∧
        fderiv ℝ g (f x0) =
          ((f0.symm : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
            (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := by
  first
  | exact _root_.inverse_function_theorem_several_variables_6_10
  | solve | apply _root_.inverse_function_theorem_several_variables_6_10 <;> assumption

#print axioms recovered_11
end Section07
end Chap06



end Recovery_F_d630b69d9a66b0bfa6ba11ee
