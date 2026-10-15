import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section02
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a1b42e6a4a4e21672df8e555



section Chap06
section Section02

/-  Definition 6.7 (Derivative in one variable): let `E ⊆ ℝ`, `f : E → ℝ`, and
`x₀ ∈ E`. A real number `L` is the derivative of `f` at `x₀` iff
`(f x - f x₀) / (x - x₀)` tends to `L` as `x → x₀` with `x ∈ E \ {x₀}`. -/

def recovered_0
    (E : Set ℝ) (f : E → ℝ) (x₀ : E) (L : ℝ) : Prop :=
  Filter.Tendsto
    (fun x : E => (f x - f x₀) / ((x : ℝ) - (x₀ : ℝ)))
    (nhdsWithin x₀ {x : E | (x : ℝ) ≠ (x₀ : ℝ)})
    (nhds L)

/-  Helper for Lemma 6.4: pointwise algebraic identity relating the
linearization error ratio and the absolute difference quotient error. -/

example : @recovered_0 = @_root_.HasDerivativeInOneVariableAt := rfl
#print axioms recovered_0

lemma recovered_1
    (E : Set ℝ) (f : E → ℝ) (x₀ : E) (L : ℝ)
    (x : E) (hx : (x : ℝ) ≠ (x₀ : ℝ)) :
    |f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))| /
        |(x : ℝ) - (x₀ : ℝ)| =
      |((f x - f x₀) / ((x : ℝ) - (x₀ : ℝ))) - L| := by
  first
  | exact _root_.helperForLemma_6_4_pointwise_absErrorRatio_eq_absQuotientSub
  | solve | apply _root_.helperForLemma_6_4_pointwise_absErrorRatio_eq_absQuotientSub <;> assumption

#print axioms recovered_1

lemma recovered_2
    (E : Set ℝ) (x₀ : E) :
    ∀ᶠ x : E in nhdsWithin (X := E) x₀ {x : E | (x : ℝ) ≠ (x₀ : ℝ)},
      (x : ℝ) ≠ (x₀ : ℝ) := by
  first
  | exact _root_.helperForLemma_6_4_eventually_ne_basepoint_on_puncturedFilter
  | solve | apply _root_.helperForLemma_6_4_eventually_ne_basepoint_on_puncturedFilter <;> assumption

#print axioms recovered_2

lemma recovered_3
    (E : Set ℝ) (f : E → ℝ) (x₀ : E) (L : ℝ) :
    (fun x : E =>
      |f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))| /
        |(x : ℝ) - (x₀ : ℝ)|)
      =ᶠ[nhdsWithin x₀ {x : E | (x : ℝ) ≠ (x₀ : ℝ)}]
    (fun x : E => |((f x - f x₀) / ((x : ℝ) - (x₀ : ℝ))) - L|) := by
  first
  | exact _root_.helperForLemma_6_4_eventuallyEq_errorRatio_absSubForm
  | solve | apply _root_.helperForLemma_6_4_eventuallyEq_errorRatio_absSubForm <;> assumption

#print axioms recovered_3

lemma recovered_4
    (E : Set ℝ) (f : E → ℝ) (x₀ : E) (L : ℝ)
    (hlimit : (x₀ : ℝ) ∈ closure (E \ {(x₀ : ℝ)})) :
    HasDerivativeInOneVariableAt E f x₀ L ↔
      Filter.Tendsto
        (fun x : E =>
          |f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))| /
            |(x : ℝ) - (x₀ : ℝ)|)
        (nhdsWithin x₀ {x : E | (x : ℝ) ≠ (x₀ : ℝ)})
        (nhds (0 : ℝ)) := by
  first
  | exact _root_.hasDerivativeInOneVariableAt_iff_tendsto_normErrorRatio_zero
  | solve | apply _root_.hasDerivativeInOneVariableAt_iff_tendsto_normErrorRatio_zero <;> assumption

#print axioms recovered_4

def recovered_5
    (n m : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : E → EuclideanSpace ℝ (Fin m))
    (x₀ : E)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) : Prop :=
  ((x₀ : EuclideanSpace ℝ (Fin n)) ∈ closure (E \ {(x₀ : EuclideanSpace ℝ (Fin n))})) ∧
    Filter.Tendsto
      (fun x : E =>
        ‖f x - (f x₀ + L ((x : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))))‖ /
          ‖(x : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖)
      (nhdsWithin x₀ {x : E | x ≠ x₀})
      (nhds (0 : ℝ))

/-  Helper for Proposition 6.8: the basepoint lies in the closure of the punctured universe. -/

example : @recovered_5 = @_root_.HasDerivativeInSeveralVariablesAt := rfl
#print axioms recovered_5

lemma recovered_6
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    x₀ ∈ closure ((Set.univ : Set (EuclideanSpace ℝ (Fin 2))) \ {x₀}) := by
  first
  | exact _root_.helperForProposition_6_8_memClosure_univ_diff_singleton
  | solve | apply _root_.helperForProposition_6_8_memClosure_univ_diff_singleton <;> assumption

#print axioms recovered_6

lemma recovered_7
    (f : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))} →
      EuclideanSpace ℝ (Fin 2))
    (hf₀ : ∀ p : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))},
      (f p) 0 = ((p : EuclideanSpace ℝ (Fin 2)) 0) ^ (2 : ℕ))
    (hf₁ : ∀ p : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))},
      (f p) 1 = ((p : EuclideanSpace ℝ (Fin 2)) 1) ^ (2 : ℕ))
    (p : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))}) :
    f p = (EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i : Fin 2 => ((p : EuclideanSpace ℝ (Fin 2)) i) ^ (2 : ℕ)) := by
  first
  | exact _root_.helperForProposition_6_8_f_eq_coordinateSquare_onSubtypeUniv
  | solve | apply _root_.helperForProposition_6_8_f_eq_coordinateSquare_onSubtypeUniv <;> assumption

#print axioms recovered_7

lemma recovered_8
    (x₀ : EuclideanSpace ℝ (Fin 2))
    (hx₀₀ : x₀ 0 = (1 : ℝ))
    (hx₀₁ : x₀ 1 = (2 : ℝ))
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL₀ : ∀ v : EuclideanSpace ℝ (Fin 2), (L v) 0 = (2 : ℝ) * v 0)
    (hL₁ : ∀ v : EuclideanSpace ℝ (Fin 2), (L v) 1 = (4 : ℝ) * v 1) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => (x i) ^ (2 : ℕ)))
      (LinearMap.toContinuousLinearMap L)
      x₀ := by
  first
  | exact _root_.helperForProposition_6_8_hasFDerivAt_coordinateSquare_at_x0
  | solve | apply _root_.helperForProposition_6_8_hasFDerivAt_coordinateSquare_at_x0 <;> assumption

#print axioms recovered_8

lemma recovered_9
    (x₀ : EuclideanSpace ℝ (Fin 2))
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hFDeriv : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => (x i) ^ (2 : ℕ)))
      (LinearMap.toContinuousLinearMap L)
      x₀) :
    Filter.Tendsto
      (fun x : EuclideanSpace ℝ (Fin 2) =>
        ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => (x i) ^ (2 : ℕ)) -
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => (x₀ i) ^ (2 : ℕ)) +
              L (x - x₀))‖ /
          ‖x - x₀‖)
      (nhdsWithin x₀ {x : EuclideanSpace ℝ (Fin 2) | x ≠ x₀})
      (nhds (0 : ℝ)) := by
  first
  | exact _root_.helperForProposition_6_8_tendsto_errorRatio_on_puncturedAmbient
  | solve | apply _root_.helperForProposition_6_8_tendsto_errorRatio_on_puncturedAmbient <;> assumption

#print axioms recovered_9

lemma recovered_10
    (x₀ : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))}) :
    nhdsWithin x₀ {x : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))} | x ≠ x₀} =
      Filter.comap (fun x : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))} =>
        (x : EuclideanSpace ℝ (Fin 2)))
        (nhdsWithin (x₀ : EuclideanSpace ℝ (Fin 2))
          {x : EuclideanSpace ℝ (Fin 2) | x ≠ (x₀ : EuclideanSpace ℝ (Fin 2))}) := by
  first
  | exact _root_.helperForProposition_6_8_nhdsWithin_puncturedSubtypeUniv_eq_comap
  | solve | apply _root_.helperForProposition_6_8_nhdsWithin_puncturedSubtypeUniv_eq_comap <;> assumption

#print axioms recovered_10

theorem recovered_11
    (x₀ : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))})
    (hx₀₀ : (x₀ : EuclideanSpace ℝ (Fin 2)) 0 = (1 : ℝ))
    (hx₀₁ : (x₀ : EuclideanSpace ℝ (Fin 2)) 1 = (2 : ℝ))
    (f : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))} →
      EuclideanSpace ℝ (Fin 2))
    (hf₀ : ∀ p : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))},
      (f p) 0 = ((p : EuclideanSpace ℝ (Fin 2)) 0) ^ (2 : ℕ))
    (hf₁ : ∀ p : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))},
      (f p) 1 = ((p : EuclideanSpace ℝ (Fin 2)) 1) ^ (2 : ℕ))
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL₀ : ∀ v : EuclideanSpace ℝ (Fin 2), (L v) 0 = (2 : ℝ) * v 0)
    (hL₁ : ∀ v : EuclideanSpace ℝ (Fin 2), (L v) 1 = (4 : ℝ) * v 1) :
    HasDerivativeInSeveralVariablesAt
      2 2
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      f
      x₀
      L := by
  first
  | exact _root_.hasDerivativeInSeveralVariablesAt_coordinateSquare_at_one_two
  | solve | apply _root_.hasDerivativeInSeveralVariablesAt_coordinateSquare_at_one_two <;> assumption

#print axioms recovered_11

theorem recovered_12
    (n m : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : E → EuclideanSpace ℝ (Fin m))
    (x₀ : E)
    (hinterior : (x₀ : EuclideanSpace ℝ (Fin n)) ∈ interior E)
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hL₁ : HasDerivativeInSeveralVariablesAt n m E f x₀ L₁)
    (hL₂ : HasDerivativeInSeveralVariablesAt n m E f x₀ L₂) :
    L₁ = L₂ := by
  exact _root_.derivativeInSeveralVariables_unique n m E f x₀ hinterior L₁ L₂ hL₁ hL₂

#print axioms recovered_12
end Section02
end Chap06



end Recovery_F_a1b42e6a4a4e21672df8e555
