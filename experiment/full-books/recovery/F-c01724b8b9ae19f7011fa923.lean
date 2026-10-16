import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section03_part3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c01724b8b9ae19f7011fa923




section Chap06
section Section03

open scoped Topology

/-  Helper for Theorem 6.1: the coordinate-sum linear-map candidate evaluates to the expected
finite sum `∑ j, v j • g j x₀`. -/

lemma recovered_0
    {n m : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    let f'fun : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
      ∑ j : Fin n,
        ContinuousLinearMap.smulRight (ContinuousLinearMap.proj j)
          ((EuclideanSpace.equiv (Fin m) ℝ) (g j x₀))
    let f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      ((EuclideanSpace.equiv (Fin m) ℝ).symm : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)).comp
        (f'fun.comp ((EuclideanSpace.equiv (Fin n) ℝ) :
          EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)))
    f' v =
      ∑ j : Fin n, v j • g j x₀ := by
  first
  | exact _root_.helperForTheorem_6_1_candidateFDeriv_apply
  | solve | apply _root_.helperForTheorem_6_1_candidateFDeriv_apply <;> assumption

#print axioms recovered_0

lemma recovered_1
    {n : ℕ}
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hFE : F ⊆ E)
    (hx₀ : x₀ ∈ interior F) :
    ∃ r > 0, Metric.ball x₀ r ⊆ F ∧ Metric.ball x₀ r ⊆ E := by
  first
  | exact _root_.helperForTheorem_6_1_ball_subset_F_and_E
  | solve | apply _root_.helperForTheorem_6_1_ball_subset_F_and_E <;> assumption

#print axioms recovered_1

lemma recovered_2
    {n m : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hcont : ∀ j : Fin n, ContinuousWithinAt (g j) F x₀)
    {j : Fin n}
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0,
      ∀ x, x ∈ F → dist x x₀ < δ → ‖g j x - g j x₀‖ < ε := by
  first
  | exact _root_.helperForTheorem_6_1_partial_closeness_single
  | solve | apply _root_.helperForTheorem_6_1_partial_closeness_single <;> assumption

#print axioms recovered_2

lemma recovered_3
    {n m : ℕ}
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hpartial : ∀ j : Fin n, ∀ x, x ∈ F → HasPartialDerivWithinAt E f x j (g j x))
    {j : Fin n}
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ F) :
    HasDerivWithinAt
      (fun t : ℝ => f (x + t • standardBasisVectorEuclidean n j))
      (g j x)
      {t : ℝ | x + t • standardBasisVectorEuclidean n j ∈ E}
      0 := by
  first
  | exact _root_.helperForTheorem_6_1_partial_to_lineDerivWithinAt_zero
  | solve | apply _root_.helperForTheorem_6_1_partial_to_lineDerivWithinAt_zero <;> assumption

#print axioms recovered_3

lemma recovered_4
    {n m : ℕ}
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hFE : F ⊆ E)
    (hx₀ : x₀ ∈ interior F)
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hcont : ∀ j : Fin n, ContinuousWithinAt (g j) F x₀)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r > 0,
      Metric.ball x₀ r ⊆ F ∧
      Metric.ball x₀ r ⊆ E ∧
      ∀ j : Fin n, ∀ x, x ∈ Metric.ball x₀ r → ‖g j x - g j x₀‖ ≤ ε := by
  first
  | exact _root_.helperForTheorem_6_1_uniform_partial_closeness_on_ball
  | solve | apply _root_.helperForTheorem_6_1_uniform_partial_closeness_on_ball <;> assumption

#print axioms recovered_4

lemma recovered_5
    {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n)) :
    (∑ j : Fin n, h j • standardBasisVectorEuclidean n j) = h := by
  first
  | exact _root_.helperForTheorem_6_1_sum_standardBasisVectorEuclidean_eq
  | solve | apply _root_.helperForTheorem_6_1_sum_standardBasisVectorEuclidean_eq <;> assumption

#print axioms recovered_5

lemma recovered_6
    {α : Type*} [AddCommGroup α]
    (u : ℕ → α)
    (n : ℕ) :
    Finset.sum (Finset.range n) (fun i => (u (i + 1) - u i)) = u n - u 0 := by
  first
  | exact _root_.helperForTheorem_6_1_sum_range_succ_sub_eq
  | solve | apply _root_.helperForTheorem_6_1_sum_range_succ_sub_eq <;> assumption

#print axioms recovered_6

lemma recovered_7
    {n : ℕ} :
    ∃ C > 0,
      ∀ h : EuclideanSpace ℝ (Fin n),
        (∑ j : Fin n, ‖h j‖) ≤ C * ‖h‖ := by
  first
  | exact _root_.helperForTheorem_6_1_sum_norm_coordinates_le_constant_mul_norm
  | solve | apply _root_.helperForTheorem_6_1_sum_norm_coordinates_le_constant_mul_norm <;> assumption

#print axioms recovered_7

lemma recovered_8
    {n : ℕ}
    {C ε : ℝ}
    (hCpos : 0 < C)
    (hεpos : 0 < ε)
    (hcoordBound :
      ∀ h : EuclideanSpace ℝ (Fin n),
        (∑ j : Fin n, ‖h j‖) ≤ C * ‖h‖)
    (h : EuclideanSpace ℝ (Fin n)) :
    let η : ℝ := ε / (2 * C)
    η * (∑ j : Fin n, ‖h j‖) ≤ ε * ‖h‖ := by
  first
  | exact _root_.helperForTheorem_6_1_eta_coordinate_sum_le_eps_norm
  | solve | apply _root_.helperForTheorem_6_1_eta_coordinate_sum_le_eps_norm <;> assumption

#print axioms recovered_8

noncomputable def recovered_9
    {n : ℕ}
    (x₀ h : EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  x₀ + ∑ j : Fin n, (if (j : ℕ) < k then h j else 0) • standardBasisVectorEuclidean n j

/-  Helper for Theorem 6.1: the Nat-indexed coordinate-prefix path starts at `x₀`. -/

example : @recovered_9 = @_root_.helperForTheorem_6_1_coordinatePrefix_nat := rfl
#print axioms recovered_9

lemma recovered_10
    {n : ℕ}
    (x₀ h : EuclideanSpace ℝ (Fin n)) :
    helperForTheorem_6_1_coordinatePrefix_nat x₀ h 0 = x₀ := by
  first
  | exact _root_.helperForTheorem_6_1_coordinatePrefix_nat_zero
  | solve | apply _root_.helperForTheorem_6_1_coordinatePrefix_nat_zero <;> assumption

#print axioms recovered_10

lemma recovered_11
    {n : ℕ}
    (x₀ h : EuclideanSpace ℝ (Fin n))
    {k : ℕ}
    (hk : k < n) :
    helperForTheorem_6_1_coordinatePrefix_nat x₀ h (k + 1)
      = helperForTheorem_6_1_coordinatePrefix_nat x₀ h k
        + h ⟨k, hk⟩ • standardBasisVectorEuclidean n ⟨k, hk⟩ := by
  first
  | exact _root_.helperForTheorem_6_1_coordinatePrefix_nat_succ
  | solve | apply _root_.helperForTheorem_6_1_coordinatePrefix_nat_succ <;> assumption

#print axioms recovered_11

lemma recovered_12
    {n : ℕ}
    (x₀ h : EuclideanSpace ℝ (Fin n)) :
    helperForTheorem_6_1_coordinatePrefix_nat x₀ h n = x₀ + h := by
  first
  | exact _root_.helperForTheorem_6_1_coordinatePrefix_nat_at_top
  | solve | apply _root_.helperForTheorem_6_1_coordinatePrefix_nat_at_top <;> assumption

#print axioms recovered_12

lemma recovered_13
    {n m : ℕ}
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ p : EuclideanSpace ℝ (Fin n)}
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {j : Fin n}
    {hj η r : ℝ}
    (hpartialLine :
      ∀ x, x ∈ F →
        HasDerivWithinAt
          (fun t : ℝ => f (x + t • standardBasisVectorEuclidean n j))
          (g j x)
          {t : ℝ | x + t • standardBasisVectorEuclidean n j ∈ E}
          0)
    (hballF : Metric.ball x₀ r ⊆ F)
    (hclose : ∀ x, x ∈ Metric.ball x₀ r → ‖g j x - g j x₀‖ ≤ η)
    (hsegE : ∀ t : ℝ, t ∈ segment ℝ (0 : ℝ) hj →
      p + t • standardBasisVectorEuclidean n j ∈ E)
    (hsegBall : ∀ t : ℝ, t ∈ segment ℝ (0 : ℝ) hj →
      p + t • standardBasisVectorEuclidean n j ∈ Metric.ball x₀ r) :
    ‖(f (p + hj • standardBasisVectorEuclidean n j) - f p) - hj • g j x₀‖ ≤ η * ‖hj‖ := by
  first
  | exact _root_.helperForTheorem_6_1_coordinate_segment_error_package
  | solve | apply _root_.helperForTheorem_6_1_coordinate_segment_error_package <;> assumption

#print axioms recovered_13

lemma recovered_14
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hbound :
      ∀ ε > 0, ∃ δ > 0,
        ∀ x, x ∈ E → dist x x₀ < δ →
          ‖f x - f x₀ - f' (x - x₀)‖ ≤ ε * ‖x - x₀‖) :
    HasFDerivWithinAt f f' E x₀ := by
  first
  | exact _root_.helperForTheorem_6_1_hasFDerivWithinAt_of_linear_remainder_bound
  | solve | apply _root_.helperForTheorem_6_1_hasFDerivWithinAt_of_linear_remainder_bound <;> assumption

#print axioms recovered_14

theorem recovered_15
    {n m : ℕ}
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hFE : F ⊆ E)
    (hx₀ : x₀ ∈ interior F)
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hpartial : ∀ j : Fin n, ∀ x, x ∈ F → HasPartialDerivWithinAt E f x j (g j x))
    (hcont : ∀ j : Fin n, ContinuousWithinAt (g j) F x₀) :
    ∃ f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m),
      HasFDerivWithinAt f f' E x₀ ∧
        ∀ v : EuclideanSpace ℝ (Fin n),
          f' v = ∑ j : Fin n, v j • g j x₀ := by
  first
  | exact _root_.hasFDerivAt_of_continuous_partialDerivWithinAt
  | solve | apply _root_.hasFDerivAt_of_continuous_partialDerivWithinAt <;> assumption

#print axioms recovered_15
end Section03
end Chap06



end Recovery_F_c01724b8b9ae19f7011fa923
