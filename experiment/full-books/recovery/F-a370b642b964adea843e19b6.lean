import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section04_part3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a370b642b964adea843e19b6




section Chap06
section Section04

/-  Helper for Proposition 6.10: pointwise gradient identity for the product of
two differentiable scalar functions on `ℝⁿ`. -/

lemma recovered_0
    {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x =
      g x • gradient f x + f x • gradient g x := by
  first
  | exact _root_.helperForProposition_6_10_gradientProduct_pointwiseIdentity
  | solve | apply _root_.helperForProposition_6_10_gradientProduct_pointwiseIdentity <;> assumption

#print axioms recovered_0

lemma recovered_1
    {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      DifferentiableAt ℝ (fun y => f y * g y) x ∧
        gradient (fun y => f y * g y) x =
          g x • gradient f x + f x • gradient g x := by
  first
  | exact _root_.helperForProposition_6_10_gradientProduct_pointwiseRule
  | solve | apply _root_.helperForProposition_6_10_gradientProduct_pointwiseRule <;> assumption

#print axioms recovered_1

lemma recovered_2
    {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} :
    (Differentiable ℝ f ∧ Differentiable ℝ g) →
      Differentiable ℝ (fun y => f y * g y) ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          gradient (fun z => f z * g z) y =
            g y • gradient f y + f y • gradient g y := by
  first
  | exact _root_.helperForProposition_6_10_gradientProduct_globalRule
  | solve | apply _root_.helperForProposition_6_10_gradientProduct_globalRule <;> assumption

#print axioms recovered_2

theorem recovered_3
    {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    :
    (∀ x : EuclideanSpace ℝ (Fin n),
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
        DifferentiableAt ℝ (fun y => f y * g y) x ∧
          gradient (fun y => f y * g y) x =
            g x • gradient f x + f x • gradient g x) ∧
    ((Differentiable ℝ f ∧ Differentiable ℝ g) →
      Differentiable ℝ (fun y => f y * g y) ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          gradient (fun z => f z * g z) y =
            g y • gradient f y + f y • gradient g y) := by
  first
  | exact _root_.gradient_product_rule
  | solve | apply _root_.gradient_product_rule <;> assumption

#print axioms recovered_3

theorem recovered_4
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    HasFDerivWithinAt (fun x => T (f x))
      ((LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0)) E x0 := by
  first
  | exact _root_.helperForProposition_6_11_hasFDerivWithinAt_linearMap_comp
  | solve | apply _root_.helperForProposition_6_11_hasFDerivWithinAt_linearMap_comp <;> assumption

#print axioms recovered_4

theorem recovered_5
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    DifferentiableWithinAt ℝ (fun x => T (f x)) E x0 := by
  first
  | exact _root_.helperForProposition_6_11_differentiableWithinAt_linearMap_comp
  | solve | apply _root_.helperForProposition_6_11_differentiableWithinAt_linearMap_comp <;> assumption

#print axioms recovered_5

theorem recovered_6
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∃ L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
      HasFDerivWithinAt (fun x => T (f x)) L E x0 ∧
      L = (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.helperForProposition_6_11_witnessForm_linearMap_comp
  | solve | apply _root_.helperForProposition_6_11_witnessForm_linearMap_comp <;> assumption

#print axioms recovered_6

theorem recovered_7
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hUnique : UniqueDiffWithinAt ℝ E x0) :
    ∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
      HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
      HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
      L1 = L2 := by
  first
  | exact _root_.pointCanonicity_linearMap_comp_of_uniqueDiffWithinAt
  | solve | apply _root_.pointCanonicity_linearMap_comp_of_uniqueDiffWithinAt <;> assumption

#print axioms recovered_7

theorem recovered_8
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hUnique : UniqueDiffWithinAt ℝ E x0) :
    fderivWithin ℝ (fun x => T (f x)) E x0 =
      (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.fderivWithin_linearMap_comp_of_uniqueDiffWithinAt
  | solve | apply _root_.fderivWithin_linearMap_comp_of_uniqueDiffWithinAt <;> assumption

#print axioms recovered_8

theorem recovered_9
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hUnique : UniqueDiffWithinAt ℝ E x0) :
    DifferentiableWithinAt ℝ (fun x => T (f x)) E x0 ∧
      fderivWithin ℝ (fun x => T (f x)) E x0 =
        (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.helperForProposition_6_11_pairResult_of_uniqueDiffWithinAt
  | solve | apply _root_.helperForProposition_6_11_pairResult_of_uniqueDiffWithinAt <;> assumption

#print axioms recovered_9

theorem recovered_10
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hUnique : UniqueDiffWithinAt ℝ E x0) :
    DifferentiableWithinAt ℝ (fun x => T (f x)) E x0 ∧
      fderivWithin ℝ (fun x => T (f x)) E x0 =
        (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.helperForProposition_6_11_withUniqueDiff
  | solve | apply _root_.helperForProposition_6_11_withUniqueDiff <;> assumption

#print axioms recovered_10

theorem recovered_11
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hCanonicity :
      ∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
        HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
        HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
        L1 = L2) :
    fderivWithin ℝ (fun x => T (f x)) E x0 =
      (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.helperForProposition_6_11_fderivWithin_linearMap_comp_of_pointCanonicity
  | solve | apply _root_.helperForProposition_6_11_fderivWithin_linearMap_comp_of_pointCanonicity <;> assumption

#print axioms recovered_11

theorem recovered_12
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hZeroF :
      HasFDerivWithinAt f
        (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    HasFDerivWithinAt (fun x => T (f x))
      (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m)) E x0 := by
  first
  | exact _root_.hasFDerivWithinAt_zero_linearMap_comp_of_hasFDerivWithinAt_zero
  | solve | apply _root_.hasFDerivWithinAt_zero_linearMap_comp_of_hasFDerivWithinAt_zero <;> assumption

#print axioms recovered_12

theorem recovered_13
    {k n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hZeroF :
      HasFDerivWithinAt f
        (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) E x0) :
    fderivWithin ℝ f E x0 = 0 := by
  first
  | exact _root_.helperForProposition_6_11_fderivWithin_eq_zero_of_hasFDerivWithinAt_zero
  | solve | apply _root_.helperForProposition_6_11_fderivWithin_eq_zero_of_hasFDerivWithinAt_zero <;> assumption

#print axioms recovered_13

theorem recovered_14
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hZeroF :
      HasFDerivWithinAt f
        (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    fderivWithin ℝ (fun x => T (f x)) E x0 = 0 := by
  first
  | exact _root_.fderivWithin_linearMap_comp_eq_zero_of_hasFDerivWithinAt_zero
  | solve | apply _root_.fderivWithin_linearMap_comp_eq_zero_of_hasFDerivWithinAt_zero <;> assumption

#print axioms recovered_14

theorem recovered_15
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hZeroF :
      HasFDerivWithinAt f
        (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    fderivWithin ℝ (fun x => T (f x)) E x0 =
      (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.fderivWithin_linearMap_comp_of_hasFDerivWithinAt_zero
  | solve | apply _root_.fderivWithin_linearMap_comp_of_hasFDerivWithinAt_zero <;> assumption

#print axioms recovered_15

theorem recovered_16
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hZeroOrCanonicity :
      HasFDerivWithinAt f
        (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) E x0 ∨
      (∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
        HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
        HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
        L1 = L2)) :
    fderivWithin ℝ (fun x => T (f x)) E x0 =
      (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.fderivWithin_linearMap_comp_of_not_uniqueDiff_of_zeroOrPointCanonicity
  | solve | apply _root_.fderivWithin_linearMap_comp_of_not_uniqueDiff_of_zeroOrPointCanonicity <;> assumption

#print axioms recovered_16

theorem recovered_17
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hZeroOrCanonicity :
      HasFDerivWithinAt f
        (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) E x0 ∨
      (∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
        HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
        HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
        L1 = L2)) :
    DifferentiableWithinAt ℝ (fun x => T (f x)) E x0 ∧
      fderivWithin ℝ (fun x => T (f x)) E x0 =
        (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.pairResult_of_not_uniqueDiff_of_zeroOrPointCanonicity
  | solve | apply _root_.pairResult_of_not_uniqueDiff_of_zeroOrPointCanonicity <;> assumption

#print axioms recovered_17

theorem recovered_18
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hNotZeroOrCanonicity :
      ¬ (HasFDerivWithinAt f
            (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) E x0 ∨
          (∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
            HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
            HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
            L1 = L2))) :
    (¬ HasFDerivWithinAt f
      (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) E x0) ∧
      (¬ ∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
          HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
          HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
          L1 = L2) := by
  first
  | exact _root_.not_zeroAndNotCanonicity_of_not_zeroOrPointCanonicity
  | solve | apply _root_.not_zeroAndNotCanonicity_of_not_zeroOrPointCanonicity <;> assumption

#print axioms recovered_18

theorem recovered_19
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hCanonicity :
      ∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
        HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
        HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
        L1 = L2) :
    fderivWithin ℝ (fun x => T (f x)) E x0 =
      (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.fderivWithin_linearMap_comp_residual_noncanonical_branch
  | solve | apply _root_.fderivWithin_linearMap_comp_residual_noncanonical_branch <;> assumption

#print axioms recovered_19

theorem recovered_20
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    HasFDerivWithinAt (fun x => T (f x))
        (fderivWithin ℝ (fun x => T (f x)) E x0) E x0 ∧
      HasFDerivWithinAt (fun x => T (f x))
        ((LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0)) E x0 := by
  first
  | exact _root_.selectedAndChainRuleCandidate_hasFDerivWithinAt_linearMap_comp
  | solve | apply _root_.selectedAndChainRuleCandidate_hasFDerivWithinAt_linearMap_comp <;> assumption

#print axioms recovered_20

theorem recovered_21
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hNotCanonicity :
      ¬ ∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
          HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
          HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
          L1 = L2) :
    ∃ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
      HasFDerivWithinAt (fun x => T (f x)) L1 E x0 ∧
      HasFDerivWithinAt (fun x => T (f x)) L2 E x0 ∧
      L1 ≠ L2 := by
  first
  | exact _root_.helperForProposition_6_11_existsUnequalWitnesses_of_notPointCanonicity
  | solve | apply _root_.helperForProposition_6_11_existsUnequalWitnesses_of_notPointCanonicity <;> assumption

#print axioms recovered_21

theorem recovered_22
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hNotCanonicity :
      ¬ ∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
          HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
          HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
          L1 = L2) :
    ∃ L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
      HasFDerivWithinAt (fun x => T (f x)) L E x0 ∧
      L ≠ fderivWithin ℝ (fun x => T (f x)) E x0 := by
  first
  | exact _root_.helperForProposition_6_11_existsWitnessNeSelected_of_notPointCanonicity
  | solve | apply _root_.helperForProposition_6_11_existsWitnessNeSelected_of_notPointCanonicity <;> assumption

#print axioms recovered_22

theorem recovered_23
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hNotCanonicity :
      ¬ ∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
          HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
          HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
          L1 = L2) :
    HasFDerivWithinAt (fun x => T (f x))
        (fderivWithin ℝ (fun x => T (f x)) E x0) E x0 ∧
      HasFDerivWithinAt (fun x => T (f x))
        ((LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0)) E x0 ∧
      ∃ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
        HasFDerivWithinAt (fun x => T (f x)) L1 E x0 ∧
        HasFDerivWithinAt (fun x => T (f x)) L2 E x0 ∧
        L1 ≠ L2 := by
  first
  | exact _root_.helperForProposition_6_11_residualWitnessData_noncanonical_branch
  | solve | apply _root_.helperForProposition_6_11_residualWitnessData_noncanonical_branch <;> assumption

#print axioms recovered_23

theorem recovered_24
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hNotCanonicity :
      ¬ ∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
          HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
          HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
          L1 = L2) :
    ∃ L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
      HasFDerivWithinAt (fun x => T (f x)) L E x0 ∧
      L ≠ (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.existsWitnessNeChainRuleCandidate_of_notPointCanonicity
  | solve | apply _root_.existsWitnessNeChainRuleCandidate_of_notPointCanonicity <;> assumption

#print axioms recovered_24

theorem recovered_25
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hCanonicity :
      ∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
        HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
        HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
        L1 = L2)
    (hUnequalWitnesses :
      ∃ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
        HasFDerivWithinAt (fun x => T (f x)) L1 E x0 ∧
        HasFDerivWithinAt (fun x => T (f x)) L2 E x0 ∧
        L1 ≠ L2) :
    False := by
  first
  | exact _root_.helperForProposition_6_11_false_of_pointCanonicity_and_unequalWitnesses
  | solve | apply _root_.helperForProposition_6_11_false_of_pointCanonicity_and_unequalWitnesses <;> assumption

#print axioms recovered_25

theorem recovered_26
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hSelected :
      HasFDerivWithinAt (fun x => T (f x))
        (fderivWithin ℝ (fun x => T (f x)) E x0) E x0)
    (hCandidate :
      HasFDerivWithinAt (fun x => T (f x))
        ((LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0)) E x0)
    (hCanonicity :
      ∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
        HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
        HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
        L1 = L2) :
    fderivWithin ℝ (fun x => T (f x)) E x0 =
      (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.selectedEq_chainRuleCandidate_of_pointCanonicity
  | solve | apply _root_.selectedEq_chainRuleCandidate_of_pointCanonicity <;> assumption

#print axioms recovered_26

theorem recovered_27
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hNotCanonicity :
      ¬ ∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
          HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
          HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
          L1 = L2)
    (hCanonicity :
      ∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
        HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
        HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
        L1 = L2) :
    False := by
  first
  | exact _root_.false_of_notPointCanonicity_and_pointCanonicity
  | solve | apply _root_.false_of_notPointCanonicity_and_pointCanonicity <;> assumption

#print axioms recovered_27

theorem recovered_28
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hSelectedAndCandidate :
      HasFDerivWithinAt (fun x => T (f x))
          (fderivWithin ℝ (fun x => T (f x)) E x0) E x0 ∧
        HasFDerivWithinAt (fun x => T (f x))
          ((LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0)) E x0)
    (hCanonicity :
      ∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
        HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
        HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
        L1 = L2) :
    fderivWithin ℝ (fun x => T (f x)) E x0 =
      (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.fderivWithin_linearMap_comp_of_selectedCandidate_and_pointCanonicity
  | solve | apply _root_.fderivWithin_linearMap_comp_of_selectedCandidate_and_pointCanonicity <;> assumption

#print axioms recovered_28

theorem recovered_29
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hCanonicity :
      ∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
        HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
        HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
        L1 = L2) :
    fderivWithin ℝ (fun x => T (f x)) E x0 =
      (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.fderivWithin_linearMap_comp_residual_noncanonical_branch
  | solve | apply _root_.fderivWithin_linearMap_comp_residual_noncanonical_branch <;> assumption

#print axioms recovered_29

theorem recovered_30
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hx0 : x0 ∈ E)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hUnique : UniqueDiffWithinAt ℝ E x0) :
    DifferentiableWithinAt ℝ (fun x => T (f x)) E x0 ∧
      fderivWithin ℝ (fun x => T (f x)) E x0 =
        (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  first
  | exact _root_.derivative_linearMap_comp_differentiableMap
  | solve | apply _root_.derivative_linearMap_comp_differentiableMap <;> assumption

#print axioms recovered_30

lemma recovered_31
    {n : ℕ}
    {x : Fin n → ℝ → ℝ}
    (hx : ∀ j : Fin n, Differentiable ℝ (x j)) :
    Differentiable ℝ (fun t : ℝ => fun j : Fin n => x j t) := by
  first
  | exact _root_.helperForProposition_6_12_gammaDifferentiable
  | solve | apply _root_.helperForProposition_6_12_gammaDifferentiable <;> assumption

#print axioms recovered_31

lemma recovered_32
    {n : ℕ}
    {x : Fin n → ℝ → ℝ}
    (hx : ∀ j : Fin n, Differentiable ℝ (x j)) :
    ∀ t : ℝ,
      deriv (fun s : ℝ => fun j : Fin n => x j s) t =
        fun j : Fin n => deriv (x j) t := by
  first
  | exact _root_.helperForProposition_6_12_derivGamma_apply
  | solve | apply _root_.helperForProposition_6_12_derivGamma_apply <;> assumption

#print axioms recovered_32

lemma recovered_33
    {n m : ℕ}
    (L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))
    (v : Fin n → ℝ) :
    L v =
      ∑ j : Fin n, (v j) • L (Pi.single j (1 : ℝ)) := by
  first
  | exact _root_.helperForProposition_6_12_clmApply_eq_sumPiSingle
  | solve | apply _root_.helperForProposition_6_12_clmApply_eq_sumPiSingle <;> assumption

#print axioms recovered_33

lemma recovered_34
    {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ → ℝ}
    (hf : Differentiable ℝ f)
    (hx : ∀ j : Fin n, Differentiable ℝ (x j)) :
    ∀ t : ℝ,
      deriv (fun s => f ((fun u j => x j u) s)) t =
        (fderiv ℝ f ((fun u j => x j u) t))
          (deriv (fun s => fun j => x j s) t) := by
  first
  | exact _root_.helperForProposition_6_12_chainRule_vectorForm
  | solve | apply _root_.helperForProposition_6_12_chainRule_vectorForm <;> assumption

#print axioms recovered_34

theorem recovered_35
    {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ → ℝ}
    (hf : Differentiable ℝ f)
    (hx : ∀ j : Fin n, Differentiable ℝ (x j)) :
    let γ : ℝ → (Fin n → ℝ) := fun t j => x j t
    Differentiable ℝ (fun t => f (γ t)) ∧
      ∀ t : ℝ,
        deriv (fun s => f (γ s)) t = (fderiv ℝ f (γ t)) (deriv γ t) ∧
          (fderiv ℝ f (γ t)) (deriv γ t) =
            ∑ j : Fin n, (deriv (x j) t) •
              (fderiv ℝ f (γ t)) (Pi.single j (1 : ℝ)) := by
  first
  | exact _root_.chainRule_along_differentiableCurve
  | solve | apply _root_.chainRule_along_differentiableCurve <;> assumption

#print axioms recovered_35
end Section04
end Chap06



end Recovery_F_a370b642b964adea843e19b6
