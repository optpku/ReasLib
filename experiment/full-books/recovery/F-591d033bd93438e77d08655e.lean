import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap06.section03
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_591d033bd93438e77d08655e




section Chap06
section Section03

open Filter
open scoped Topology

/-  Definition 6.3.1: For a set `U ⊆ ℝ²`, a function `F : U → ℝ` is continuous
at `(x, y) ∈ U` if for every sequence `(xₙ, yₙ)` of points of `U` with
`xₙ → x` and `yₙ → y`, we have `F (xₙ, yₙ) → F (x, y)`. It is continuous if it
is continuous at every point of `U`. -/

def recovered_0 (U : Set (ℝ × ℝ)) (F : U → ℝ) (p : U) : Prop :=
  ∀ s : ℕ → U,
    Tendsto (fun n => (s n).1.1) atTop (𝓝 p.1.1) →
      Tendsto (fun n => (s n).1.2) atTop (𝓝 p.1.2) →
        Tendsto (fun n => F (s n)) atTop (𝓝 (F p))

/-  Sequential continuity on `U` means sequential continuity at every point of
`U`. -/

example : @recovered_0 = @_root_.sequentialContinuousAt := rfl
#print axioms recovered_0

def recovered_1 (U : Set (ℝ × ℝ)) (F : U → ℝ) : Prop :=
  ∀ p : U, sequentialContinuousAt U F p

-- Coordinatewise convergence for a sequence in a subtype of `ℝ × ℝ`.

example : @recovered_1 = @_root_.sequentialContinuous := rfl
#print axioms recovered_1

lemma recovered_2 {U : Set (ℝ × ℝ)} {p : U} {s : ℕ → U} :
    Tendsto s atTop (𝓝 p) ↔
      Tendsto (fun n => (s n).1.1) atTop (𝓝 p.1.1) ∧
      Tendsto (fun n => (s n).1.2) atTop (𝓝 p.1.2) := by
  first
  | exact _root_.tendsto_subtype_coord_iff
  | solve | apply _root_.tendsto_subtype_coord_iff <;> assumption

#print axioms recovered_2

theorem recovered_3 {U : Set (ℝ × ℝ)} {F : U → ℝ} {p : U} :
    sequentialContinuousAt U F p ↔ ContinuousAt F p := by
  first
  | exact _root_.sequentialContinuousAt_iff
  | solve | apply _root_.sequentialContinuousAt_iff <;> assumption

#print axioms recovered_3

theorem recovered_4 {U : Set (ℝ × ℝ)} {F : U → ℝ} :
    sequentialContinuous U F ↔ Continuous F := by
  first
  | exact _root_.sequentialContinuous_iff
  | solve | apply _root_.sequentialContinuous_iff <;> assumption

#print axioms recovered_4

theorem recovered_5
    {a b c d : ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Ioo c d) (F : ℝ → ℝ → ℝ)
    (hcont :
      ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
        (Set.Icc a b ×ˢ Set.Icc c d))
    (hLip :
      ∃ L, 0 ≤ L ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, ∀ z ∈ Set.Icc c d,
        |F x y - F x z| ≤ L * |y - z|) :
    ∃ h, 0 < h ∧ Set.Icc (x₀ - h) (x₀ + h) ⊆ Set.Icc a b ∧
      ∃ f : ℝ → ℝ,
        ContinuousOn f (Set.Icc (x₀ - h) (x₀ + h)) ∧
        (∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), f x ∈ Set.Icc c d) ∧
        (∀ x ∈ Set.Ioo (x₀ - h) (x₀ + h), HasDerivAt f (F x (f x)) x) ∧
        f x₀ = y₀ ∧
        ∀ g : ℝ → ℝ,
          ContinuousOn g (Set.Icc (x₀ - h) (x₀ + h)) →
          (∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), g x ∈ Set.Icc c d) →
          (∀ x ∈ Set.Ioo (x₀ - h) (x₀ + h), HasDerivAt g (F x (g x)) x) →
          g x₀ = y₀ →
          Set.EqOn g f (Set.Icc (x₀ - h) (x₀ + h)) := by
  first
  | exact _root_.picard_existence_uniqueness
  | solve | apply _root_.picard_existence_uniqueness <;> assumption

#print axioms recovered_5

lemma recovered_6 :
    ∃ h, 0 < h ∧ h < (1 / 2 : ℝ) ∧
      ∃ f : ℝ → ℝ,
        (∀ x ∈ Set.Icc (-h) h, HasDerivAt f (f x) x) ∧ f 0 = 1 ∧
          ∀ g : ℝ → ℝ,
            (∀ x ∈ Set.Icc (-h) h, HasDerivAt g (g x) x) ∧ g 0 = 1 →
              Set.EqOn g f (Set.Icc (-h) h) := by
  first
  | exact _root_.picard_exponential_example
  | solve | apply _root_.picard_exponential_example <;> assumption

#print axioms recovered_6

lemma recovered_7 :
    ∃! f : ℝ → ℝ,
      (∀ x : ℝ, HasDerivAt f (f x) x) ∧ f 0 = 1 := by
  first
  | exact _root_.exp_unique_solution
  | solve | apply _root_.exp_unique_solution <;> assumption

#print axioms recovered_7

lemma recovered_8 {x : ℝ} (hx : x < 1) : (1 - x) ≠ 0 := by
  first
  | exact _root_.one_sub_ne_zero_of_lt
  | solve | apply _root_.one_sub_ne_zero_of_lt <;> assumption

#print axioms recovered_8

lemma recovered_9 {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun x : ℝ => (1 - x)⁻¹) ((1 - x) ^ 2)⁻¹ x := by
  first
  | exact _root_.hasDerivAt_inv_one_sub
  | solve | apply _root_.hasDerivAt_inv_one_sub <;> assumption

#print axioms recovered_9

lemma recovered_10 :
    ∃ f : ℝ → ℝ,
      (∀ x, x < (1 : ℝ) → HasDerivAt f ((f x) ^ 2) x) ∧
        f 0 = 1 ∧ ∀ x, x < (1 : ℝ) → f x = (1 - x)⁻¹ := by
  first
  | exact _root_.quadratic_ode_example
  | solve | apply _root_.quadratic_ode_example <;> assumption

#print axioms recovered_10

lemma recovered_11 :
    ∃ f g : ℝ → ℝ,
      f ≠ g ∧ f 0 = 0 ∧ g 0 = 0 ∧
        (∀ x, HasDerivAt f (2 * Real.sqrt (|f x|)) x) ∧
        (∀ x, HasDerivAt g (2 * Real.sqrt (|g x|)) x) := by
  first
  | exact _root_.sqrt_abs_ode_nonunique
  | solve | apply _root_.sqrt_abs_ode_nonunique <;> assumption

#print axioms recovered_11

noncomputable def recovered_12 : ℝ → ℝ := by
  classical
  exact fun x =>
    if x ∈ Set.range (fun r : ℚ => (r : ℝ)) then (0 : ℝ) else 1


example : @recovered_12 = @_root_.dirichletPhi := rfl
#print axioms recovered_12

lemma recovered_13 {x : ℝ}
    (hx : x ∈ Set.range (fun r : ℚ => (r : ℝ))) :
    dirichletPhi x = 0 := by
  first
  | exact _root_.dirichletPhi_value_rational
  | solve | apply _root_.dirichletPhi_value_rational <;> assumption

#print axioms recovered_13

lemma recovered_14 {x : ℝ}
    (hx : x ∉ Set.range (fun r : ℚ => (r : ℝ))) :
    dirichletPhi x = 1 := by
  first
  | exact _root_.dirichletPhi_value_irrational
  | solve | apply _root_.dirichletPhi_value_irrational <;> assumption

#print axioms recovered_14

lemma recovered_15 {f : ℝ → ℝ} {x : ℝ}
    (h : HasDerivAt f (dirichletPhi x) x) :
    deriv f x = dirichletPhi x := by
  first
  | exact _root_.deriv_eq_dirichletPhi_of_hasDerivAt
  | solve | apply _root_.deriv_eq_dirichletPhi_of_hasDerivAt <;> assumption

#print axioms recovered_15

lemma recovered_16 : ∃ b, 0 < b ∧ b < 1 ∧ Irrational b := by
  first
  | exact _root_.exists_irrational_in_Ioo_0_1
  | solve | apply _root_.exists_irrational_in_Ioo_0_1 <;> assumption

#print axioms recovered_16

lemma recovered_17 :
    ¬ ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ ∀ x, HasDerivAt f (dirichletPhi x) x := by
  first
  | exact _root_.no_solution_dirichlet_ode
  | solve | apply _root_.no_solution_dirichlet_ode <;> assumption

#print axioms recovered_17
end Section03
end Chap06



end Recovery_F_591d033bd93438e77d08655e
