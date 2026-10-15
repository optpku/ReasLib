import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap04.section04
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_13e5b97ef0b8e6e897594f47



open scoped Topology

section Chap04
section Section04

/-  Lemma 4.4.1: If `I, J ⊆ ℝ` are intervals and `f : ℝ → ℝ` is strictly
monotone on `I`, maps `I` onto `J`, is differentiable at `x₀ ∈ I`, and
`f' x₀ ≠ 0`, then the inverse satisfies
`(f ⁻¹)' (f x₀) = 1 / f' x₀`. If moreover `f` is continuously differentiable
with derivative never zero on `I`, then the inverse is continuously
differentiable on `J`. -/

lemma recovered_0 {I J : Set ℝ} {f : ℝ → ℝ} {x0 f'x0 : ℝ}
    (hI : Set.OrdConnected I) (hJ : Set.OrdConnected J)
    (hmono : StrictMonoOn f I) (hmap : Set.MapsTo f I J) (hsurj : Set.SurjOn f I J)
    (hx0 : x0 ∈ I)
    (hdiff : HasDerivWithinAt f f'x0 I x0) (hzero : f'x0 ≠ 0) :
    HasDerivWithinAt (fun y => Function.invFunOn f I y) (f'x0)⁻¹ J (f x0) := by
  first
  | exact _root_.inverse_derivative_at
  | solve | apply _root_.inverse_derivative_at <;> assumption

#print axioms recovered_0

lemma recovered_1 {I J : Set ℝ} {f : ℝ → ℝ} (hI : Set.OrdConnected I)
    (hJ : Set.OrdConnected J) (hmono : StrictMonoOn f I) (hmap : Set.MapsTo f I J)
    (hsurj : Set.SurjOn f I J) (hcont : ContDiffOn ℝ 1 f I)
    (hzero : ∀ x ∈ I, derivWithin f I x ≠ 0) :
    ContDiffOn ℝ 1 (fun y => Function.invFunOn f I y) J := by
  first
  | exact _root_.inverse_contDiff_on
  | solve | apply _root_.inverse_contDiff_on <;> assumption

#print axioms recovered_1

lemma recovered_2 {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) :
    ∃ δ > 0, Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Set.Ioo a b := by
  first
  | exact _root_.exists_Ioo_subset_of_mem
  | solve | apply _root_.exists_Ioo_subset_of_mem <;> assumption

#print axioms recovered_2

theorem recovered_3 {a b x0 : ℝ} (f : ℝ → ℝ)
    (hx0 : x0 ∈ Set.Ioo a b) (hcont : ContDiffOn ℝ 1 f (Set.Ioo a b))
    (hderiv : derivWithin f (Set.Ioo a b) x0 ≠ 0) :
    ∃ I J : Set ℝ, IsOpen I ∧ x0 ∈ I ∧ I ⊆ Set.Ioo a b ∧ J = f '' I ∧
      Set.InjOn f I ∧ Set.SurjOn f I J ∧
        ∃ g : ℝ → ℝ, Set.MapsTo g J I ∧ Set.SurjOn g J I ∧
          (∀ x ∈ I, g (f x) = x) ∧ (∀ y ∈ J, f (g y) = y) ∧
          ContDiffOn ℝ 1 g J ∧ ∀ y ∈ J, derivWithin g J y =
            (derivWithin f (Set.Ioo a b) (g y))⁻¹ := by
  first
  | exact _root_.inverse_function_open_interval
  | solve | apply _root_.inverse_function_open_interval <;> assumption

#print axioms recovered_3

theorem recovered_4 (n : ℕ) (hn : 0 < n) (x : ℝ)
    (hx : 0 ≤ x) :
    (∃! y : ℝ, 0 ≤ y ∧ y ^ n = x) ∧
      ∃ g : ℝ → ℝ, g = (fun t => t ^ (1 / (n : ℝ))) ∧
        ContDiffOn ℝ 1 g (Set.Ioi 0) ∧
        ∀ t ∈ Set.Ioi (0 : ℝ),
          derivWithin g (Set.Ioi 0) t =
            (1 / (n : ℝ)) * t ^ (((1 : ℝ) - (n : ℝ)) / (n : ℝ)) := by
  first
  | exact _root_.nth_root_exists_unique_and_deriv
  | solve | apply _root_.nth_root_exists_unique_and_deriv <;> assumption

#print axioms recovered_4

theorem recovered_5 {x0 : ℝ} (hx0 : 0 < x0) :
    derivWithin (fun x : ℝ => x ^ 2) (Set.Ioi 0) x0 ≠ 0 ∧
      Set.InjOn (fun x : ℝ => x ^ 2) (Set.Ioi 0) ∧
        (∀ I : Set ℝ, IsOpen I → Set.OrdConnected I → x0 ∈ I →
          Set.InjOn (fun x : ℝ => x ^ 2) I → I ⊆ Set.Ioi 0) := by
  first
  | exact _root_.inverse_function_example_square
  | solve | apply _root_.inverse_function_example_square <;> assumption

#print axioms recovered_5

theorem recovered_6 :
    ContDiff ℝ 1 (fun x : ℝ => x ^ 3) ∧
      StrictMono (fun x : ℝ => x ^ 3) ∧ Function.Surjective (fun x : ℝ => x ^ 3) ∧
        deriv (fun x : ℝ => x ^ 3) 0 = 0 ∧
          ∃ g : ℝ → ℝ, Function.LeftInverse g (fun x : ℝ => x ^ 3) ∧
            Function.RightInverse g (fun x : ℝ => x ^ 3) ∧
              ¬ DifferentiableAt ℝ g 0 := by
  first
  | exact _root_.cube_inverse_not_differentiable_at_zero
  | solve | apply _root_.cube_inverse_not_differentiable_at_zero <;> assumption

#print axioms recovered_6
end Section04
end Chap04



end Recovery_F_13e5b97ef0b8e6e897594f47
