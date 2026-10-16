import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section03_part4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_463dc2ab7d8e22d4c0f1bb47




section Chap06
section Section03

open scoped Topology

/-  Helper for Theorem 6.2: specialize Theorem 6.1 to `E = F` and `F = U` to package the
within-`F` Fréchet derivative at `x₀` together with its coordinate-sum evaluation formula. -/

lemma recovered_0
    {n m : ℕ}
    {F U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀U : x₀ ∈ interior U)
    (hUF : U ⊆ F)
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hpartial : ∀ j : Fin n, ∀ x, x ∈ U → HasPartialDerivWithinAt F f x j (g j x))
    (hcont : ∀ j : Fin n, ContinuousWithinAt (g j) U x₀) :
    ∃ f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m),
      HasFDerivWithinAt f f' F x₀ ∧
        ∀ w : EuclideanSpace ℝ (Fin n),
          f' w = ∑ j : Fin n, w j • g j x₀ := by
  first
  | exact _root_.helperForTheorem_6_2_fderiv_data_from_6_1
  | solve | apply _root_.helperForTheorem_6_2_fderiv_data_from_6_1 <;> assumption

#print axioms recovered_0

lemma recovered_1
    {n m : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hx₀F : x₀ ∈ interior F)
    (hfd : HasFDerivWithinAt f f' F x₀)
    (hf' : ∀ w : EuclideanSpace ℝ (Fin n), f' w = ∑ j : Fin n, w j • g j x₀) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ F})
      (𝓝 (∑ j : Fin n, v j • g j x₀)) := by
  first
  | exact _root_.helperForTheorem_6_2_directional_limit_to_sum
  | solve | apply _root_.helperForTheorem_6_2_directional_limit_to_sum <;> assumption

#print axioms recovered_1

lemma recovered_2
    {m : ℕ}
    {L : Filter ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin m)}
    (hφ : Filter.Tendsto φ L (𝓝 y))
    (i : Fin m) :
    Filter.Tendsto (fun t : ℝ => (φ t) i) L (𝓝 (y i)) := by
  first
  | exact _root_.helperForTheorem_6_2_component_limit_from_vector_limit
  | solve | apply _root_.helperForTheorem_6_2_component_limit_from_vector_limit <;> assumption

#print axioms recovered_2

lemma recovered_3
    {n m : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n))
    (i : Fin m) :
    ((∑ j : Fin n, v j • g j x₀) i)
      = dotProduct v (fun j : Fin n => (g j x₀) i) := by
  first
  | exact _root_.helperForTheorem_6_2_sum_component_eq_dotProduct
  | solve | apply _root_.helperForTheorem_6_2_sum_component_eq_dotProduct <;> assumption

#print axioms recovered_3

theorem recovered_4
    {n m : ℕ}
    {F U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀F : x₀ ∈ interior F)
    (hx₀U : x₀ ∈ interior U)
    (hUF : U ⊆ F)
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hpartial : ∀ j : Fin n, ∀ x, x ∈ U → HasPartialDerivWithinAt F f x j (g j x))
    (hcont : ∀ j : Fin n, ContinuousWithinAt (g j) U x₀)
    (v : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ F})
      (𝓝 (∑ j : Fin n, v j • g j x₀)) ∧
      (m = 1 →
        ∀ i : Fin m,
          Filter.Tendsto
            (fun t : ℝ => (t⁻¹ • (f (x₀ + t • v) - f x₀)) i)
            (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ F})
            (𝓝 (dotProduct v (fun j : Fin n => (g j x₀) i)))) := by
  first
  | exact _root_.directionalDerivWithinAt_eq_sum_partialDeriv_of_continuousAt
  | solve | apply _root_.directionalDerivWithinAt_eq_sum_partialDeriv_of_continuousAt <;> assumption

#print axioms recovered_4
end Section03
end Chap06



end Recovery_F_463dc2ab7d8e22d4c0f1bb47
