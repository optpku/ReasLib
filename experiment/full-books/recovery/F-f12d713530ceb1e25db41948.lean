import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section05
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f12d713530ceb1e25db41948



section Chap06
section Section05

/-  Definition 6.12 (Twice continuous differentiability): let `E ⊆ ℝⁿ` be open and
`f : ℝⁿ → ℝᵐ`. The map `f` is twice continuously differentiable (class `C²`) on `E`
when it is continuously differentiable on `E` and each first-order partial derivative
map is continuously differentiable on `E`. We encode this with the openness
hypothesis together with `ContDiffOn ℝ 2 f E`. -/

def recovered_0
    {n m : ℕ}
    (E : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  IsOpen E ∧ ContDiffOn ℝ 2 f E

/-  Theorem 6.5: (Clairaut's theorem) let `E ⊆ ℝⁿ` be open and let
`f : ℝⁿ → ℝᵐ` be of class `C²` on `E`. Then for every `x₀ ∈ E` and all indices
`i, j`, the mixed second partial derivatives exist and commute. Componentwise,
for each `ℓ`,
`∂²f_ℓ/(∂xⱼ ∂xᵢ) (x₀) = ∂²f_ℓ/(∂xᵢ ∂xⱼ) (x₀)`;
equivalently, the corresponding vector-valued mixed derivatives are equal. -/

example : @recovered_0 = @_root_.IsTwiceContinuouslyDifferentiableOn := rfl
#print axioms recovered_0

theorem recovered_1
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hE : IsOpen E)
    (hf : ContDiffOn ℝ 2 f E) :
    ∀ ⦃x₀ : EuclideanSpace ℝ (Fin n)⦄, x₀ ∈ E →
      ∀ i j : Fin n,
        DifferentiableWithinAt ℝ
          (fun x => fderivWithin ℝ f E x (EuclideanSpace.single i (1 : ℝ))) E x₀ ∧
        DifferentiableWithinAt ℝ
          (fun x => fderivWithin ℝ f E x (EuclideanSpace.single j (1 : ℝ))) E x₀ ∧
        (∀ ℓ : Fin m,
          (fderivWithin ℝ (fun x => fderivWithin ℝ f E x (EuclideanSpace.single i (1 : ℝ))) E x₀
              (EuclideanSpace.single j (1 : ℝ))) ℓ
            =
          (fderivWithin ℝ (fun x => fderivWithin ℝ f E x (EuclideanSpace.single j (1 : ℝ))) E x₀
              (EuclideanSpace.single i (1 : ℝ))) ℓ) ∧
        fderivWithin ℝ (fun x => fderivWithin ℝ f E x (EuclideanSpace.single i (1 : ℝ))) E x₀
            (EuclideanSpace.single j (1 : ℝ))
          =
        fderivWithin ℝ (fun x => fderivWithin ℝ f E x (EuclideanSpace.single j (1 : ℝ))) E x₀
            (EuclideanSpace.single i (1 : ℝ)) := by
  first
  | exact _root_.clairaut_mixed_partials_within
  | solve | apply _root_.clairaut_mixed_partials_within <;> assumption

#print axioms recovered_1
end Section05
end Chap06



end Recovery_F_f12d713530ceb1e25db41948
