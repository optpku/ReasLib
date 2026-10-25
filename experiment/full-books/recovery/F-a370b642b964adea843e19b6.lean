import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section04_part3
import Analysis2_Tao_2022.Chap06.section04_part2
import ReasLib.Analysis.Calculus.Curve
import ReasLib.Analysis.Calculus.FDerivWithin
import ReasLib.Analysis.Calculus.Gradient
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a370b642b964adea843e19b6

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




section Chap06
section Section04

                                                                               
                                               

lemma recovered_0
    {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x =
      g x • gradient f x + f x • gradient g x := by
  first
  | exact _root_.gradient_mul
  | exact _root_.gradient_mul (n := n) (f := f) (g := g) (x := x) (hf := hf) (hg := hg)
  | solve | apply _root_.gradient_mul <;> assumption
  | solve | symm; apply _root_.gradient_mul <;> assumption

#print axioms recovered_0
alias «helperForProposition_6_10_gradientProduct_pointwiseIdentity» := recovered_0

lemma recovered_1
    {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      DifferentiableAt ℝ (fun y => f y * g y) x ∧
        gradient (fun y => f y * g y) x =
          g x • gradient f x + f x • gradient g x := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap06.section04_part3.0.helperForProposition_6_10_gradientProduct_pointwiseRule")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap06.section04_part3.0.helperForProposition_6_10_gradientProduct_pointwiseRule") (n := n) (f := f) (g := g) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap06.section04_part3.0.helperForProposition_6_10_gradientProduct_pointwiseRule") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap06.section04_part3.0.helperForProposition_6_10_gradientProduct_pointwiseRule") <;> assumption

#print axioms recovered_1
alias «helperForProposition_6_10_gradientProduct_pointwiseRule» := recovered_1

lemma recovered_2
    {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} :
    (Differentiable ℝ f ∧ Differentiable ℝ g) →
      Differentiable ℝ (fun y => f y * g y) ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          gradient (fun z => f z * g z) y =
            g y • gradient f y + f y • gradient g y := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap06.section04_part3.0.helperForProposition_6_10_gradientProduct_globalRule")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap06.section04_part3.0.helperForProposition_6_10_gradientProduct_globalRule") (n := n) (f := f) (g := g)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap06.section04_part3.0.helperForProposition_6_10_gradientProduct_globalRule") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap06.section04_part3.0.helperForProposition_6_10_gradientProduct_globalRule") <;> assumption

#print axioms recovered_2
alias «helperForProposition_6_10_gradientProduct_globalRule» := recovered_2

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
  | exact _root_.gradient_product_rule (n := n) (f := f) (g := g)
  | solve | apply _root_.gradient_product_rule <;> assumption
  | solve | symm; apply _root_.gradient_product_rule <;> assumption

#print axioms recovered_3
alias «gradient_product_rule» := recovered_3

theorem recovered_4
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    HasFDerivWithinAt (fun x => T (f x))
      ((LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0)) E x0 := by
  exact
    (LinearMap.toContinuousLinearMap T).hasFDerivAt.comp_hasFDerivWithinAt x0
      hf.hasFDerivWithinAt

/-  Helper for Proposition 6.11: the composition with a linear map is
within-differentiable at the base point. -/

#print axioms recovered_4
alias «helperForProposition_6_11_hasFDerivWithinAt_linearMap_comp» := recovered_4

theorem recovered_5
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    DifferentiableWithinAt ℝ (fun x => T (f x)) E x0 := by
  exact
    (helperForProposition_6_11_hasFDerivWithinAt_linearMap_comp (hf := hf)
      (T := T)).differentiableWithinAt

/-  Helper for Proposition 6.11: witness-form chain-rule statement for
`fun x => T (f x)` within `E` at `x0`. -/

#print axioms recovered_5
alias «helperForProposition_6_11_differentiableWithinAt_linearMap_comp» := recovered_5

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
  refine
    ⟨(LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0), ?_, rfl⟩
  exact
    helperForProposition_6_11_hasFDerivWithinAt_linearMap_comp (hf := hf)
      (T := T)

/-  Helper for Proposition 6.11: `UniqueDiffWithinAt` gives pointwise
canonicity of within-derivative witnesses for `fun x => T (f x)` at `x0`. -/

#print axioms recovered_6
alias «helperForProposition_6_11_witnessForm_linearMap_comp» := recovered_6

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
  intro L1 L2 hL1 hL2
  exact hUnique.eq hL1 hL2

/-  Helper for Proposition 6.11: under `UniqueDiffWithinAt`, the selected
within derivative of `fun x => T (f x)` is
`(LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0)`. -/

#print axioms recovered_7
alias «helperForProposition_6_11_pointCanonicity_linearMap_comp_of_uniqueDiffWithinAt» := recovered_7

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
  exact
    (helperForProposition_6_11_hasFDerivWithinAt_linearMap_comp (hf := hf)
      (T := T)).fderivWithin hUnique
#print axioms recovered_8
alias «helperForProposition_6_11_fderivWithin_linearMap_comp_of_uniqueDiffWithinAt» := recovered_8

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
  refine ⟨?_, ?_⟩
  · exact
      helperForProposition_6_11_differentiableWithinAt_linearMap_comp
        (hf := hf) (T := T)
  · exact
      helperForProposition_6_11_fderivWithin_linearMap_comp_of_uniqueDiffWithinAt
        (hf := hf) (T := T) hUnique
#print axioms recovered_9
alias «helperForProposition_6_11_pairResult_of_uniqueDiffWithinAt» := recovered_9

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
  exact
    helperForProposition_6_11_pairResult_of_uniqueDiffWithinAt
      (hf := hf) (T := T) hUnique
#print axioms recovered_10
alias «helperForProposition_6_11_withUniqueDiff» := recovered_10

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
  have hSelected :
      HasFDerivWithinAt (fun x => T (f x))
        (fderivWithin ℝ (fun x => T (f x)) E x0) E x0 := by
    exact
      (helperForProposition_6_11_differentiableWithinAt_linearMap_comp
        (hf := hf) (T := T)).hasFDerivWithinAt
  rcases helperForProposition_6_11_witnessForm_linearMap_comp (hf := hf)
      (T := T) with ⟨L, hLDeriv, hLDef⟩
  have hSelectedEqL : fderivWithin ℝ (fun x => T (f x)) E x0 = L := by
    exact hCanonicity _ _ hSelected hLDeriv
  calc
    fderivWithin ℝ (fun x => T (f x)) E x0 = L := hSelectedEqL
    _ = (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := hLDef

/-  Helper for Proposition 6.11: a zero within-derivative witness for `f` at
`x0` induces a zero within-derivative witness for `fun x => T (f x)`. -/

#print axioms recovered_11
alias «helperForProposition_6_11_fderivWithin_linearMap_comp_of_pointCanonicity» := recovered_11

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
  simpa using
    (LinearMap.toContinuousLinearMap T).hasFDerivAt.comp_hasFDerivWithinAt x0 hZeroF

/-  Helper for Proposition 6.11: if `f` has zero within-derivative witness at
`x0`, then the selected within derivative of `f` at `(E, x0)` is zero. -/

#print axioms recovered_12
alias «helperForProposition_6_11_hasFDerivWithinAt_zero_linearMap_comp_of_hasFDerivWithinAt_zero» := recovered_12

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
  | exact _root_.HasFDerivWithinAt.fderivWithin_eq_zero
  | exact _root_.HasFDerivWithinAt.fderivWithin_eq_zero (k := k) (n := n) (E := E) (f := f) (x0 := x0) (hZeroF := hZeroF)
  | solve | apply _root_.HasFDerivWithinAt.fderivWithin_eq_zero <;> assumption
  | solve | symm; apply _root_.HasFDerivWithinAt.fderivWithin_eq_zero <;> assumption

#print axioms recovered_13
alias «helperForProposition_6_11_fderivWithin_eq_zero_of_hasFDerivWithinAt_zero» := recovered_13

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
  have hZeroComp :
      HasFDerivWithinAt (fun x => T (f x))
        (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m)) E x0 :=
    helperForProposition_6_11_hasFDerivWithinAt_zero_linearMap_comp_of_hasFDerivWithinAt_zero
      (hZeroF := hZeroF) (T := T)
  simp [fderivWithin, hZeroComp]
#print axioms recovered_14
alias «helperForProposition_6_11_fderivWithin_linearMap_comp_eq_zero_of_hasFDerivWithinAt_zero» := recovered_14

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
  have hLhs : fderivWithin ℝ (fun x => T (f x)) E x0 = 0 := by
    exact
      helperForProposition_6_11_fderivWithin_linearMap_comp_eq_zero_of_hasFDerivWithinAt_zero
        (hZeroF := hZeroF) (T := T)
  have hRhs :
      (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) = 0 := by
    have hFderivZero : fderivWithin ℝ f E x0 = 0 := by
      exact
        helperForProposition_6_11_fderivWithin_eq_zero_of_hasFDerivWithinAt_zero
          (hZeroF := hZeroF)
    simp [hFderivZero]
  rw [hLhs, hRhs]
#print axioms recovered_15
alias «helperForProposition_6_11_fderivWithin_linearMap_comp_of_hasFDerivWithinAt_zero» := recovered_15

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
  rcases hZeroOrCanonicity with hZeroF | hCanonicity
  · exact
      helperForProposition_6_11_fderivWithin_linearMap_comp_of_hasFDerivWithinAt_zero
        (hZeroF := hZeroF) (T := T)
  · exact
      helperForProposition_6_11_fderivWithin_linearMap_comp_of_pointCanonicity
        (hf := hf) (T := T) hCanonicity
#print axioms recovered_16
alias «helperForProposition_6_11_fderivWithin_linearMap_comp_of_not_uniqueDiff_of_zeroOrPointCanonicity» := recovered_16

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
  refine ⟨?_, ?_⟩
  · exact
      helperForProposition_6_11_differentiableWithinAt_linearMap_comp
        (hf := hf) (T := T)
  · exact
      helperForProposition_6_11_fderivWithin_linearMap_comp_of_not_uniqueDiff_of_zeroOrPointCanonicity
        (hf := hf) (T := T) hZeroOrCanonicity
#print axioms recovered_17
alias «helperForProposition_6_11_pairResult_of_not_uniqueDiff_of_zeroOrPointCanonicity» := recovered_17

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
  constructor
  · intro hZeroF
    exact hNotZeroOrCanonicity (Or.inl hZeroF)
  · intro hCanonicity
    exact hNotZeroOrCanonicity (Or.inr hCanonicity)
#print axioms recovered_18
alias «helperForProposition_6_11_not_zeroAndNotCanonicity_of_not_zeroOrPointCanonicity» := recovered_18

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
  exact
    helperForProposition_6_11_fderivWithin_linearMap_comp_of_pointCanonicity
      (hf := hf) (T := T) hCanonicity
#print axioms recovered_19
alias «helperForProposition_6_11_fderivWithin_linearMap_comp_residual_of_pointCanonicity» := recovered_19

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
  refine ⟨?_, ?_⟩
  · exact
      (helperForProposition_6_11_differentiableWithinAt_linearMap_comp
        (hf := hf) (T := T)).hasFDerivWithinAt
  · exact
      helperForProposition_6_11_hasFDerivWithinAt_linearMap_comp (hf := hf)
        (T := T)
#print axioms recovered_20
alias «helperForProposition_6_11_selectedAndChainRuleCandidate_hasFDerivWithinAt_linearMap_comp» := recovered_20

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
  classical
  by_contra hNoCounterexample
  apply hNotCanonicity
  intro L1 L2 hL1 hL2
  by_contra hNe
  apply hNoCounterexample
  exact ⟨L1, L2, hL1, hL2, hNe⟩

/-  Helper for Proposition 6.11: failure of pointwise canonicity yields a
within-derivative witness distinct from the selected `fderivWithin` witness
for `fun x => T (f x)` at `(E, x0)`. -/

#print axioms recovered_21
alias «helperForProposition_6_11_existsUnequalWitnesses_of_notPointCanonicity» := recovered_21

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
  rcases
      helperForProposition_6_11_existsUnequalWitnesses_of_notPointCanonicity
        (T := T) hNotCanonicity with ⟨L1, L2, hL1, hL2, hNe⟩
  by_cases hEq1 : L1 = fderivWithin ℝ (fun x => T (f x)) E x0
  · refine ⟨L2, hL2, ?_⟩
    intro hEq2
    apply hNe
    calc
      L1 = fderivWithin ℝ (fun x => T (f x)) E x0 := hEq1
      _ = L2 := hEq2.symm
  · exact ⟨L1, hL1, hEq1⟩

/-  Helper for Proposition 6.11: in the residual non-canonical branch, one can
collect the selected within-derivative witness, the chain-rule-candidate
witness, and a pair of distinct within-derivative witnesses. -/

#print axioms recovered_22
alias «helperForProposition_6_11_existsWitnessNeSelected_of_notPointCanonicity» := recovered_22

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
  rcases
      helperForProposition_6_11_selectedAndChainRuleCandidate_hasFDerivWithinAt_linearMap_comp
        (hf := hf) (T := T) with ⟨hSelected, hCandidate⟩
  refine ⟨hSelected, hCandidate, ?_⟩
  exact
    helperForProposition_6_11_existsUnequalWitnesses_of_notPointCanonicity
      (T := T) hNotCanonicity
#print axioms recovered_23
alias «helperForProposition_6_11_residualWitnessData_noncanonical_branch» := recovered_23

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
  rcases
      helperForProposition_6_11_residualWitnessData_noncanonical_branch
        (hf := hf) (T := T) hNotCanonicity with
      ⟨_hSelected, _hCandidate, hUnequalWitnesses⟩
  rcases hUnequalWitnesses with ⟨L1, L2, hL1, hL2, hNe⟩
  by_cases hEq1 :
      L1 = (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0)
  · refine ⟨L2, hL2, ?_⟩
    intro hEq2
    apply hNe
    calc
      L1 = (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := hEq1
      _ = L2 := hEq2.symm
  · exact ⟨L1, hL1, hEq1⟩

/-  Helper for Proposition 6.11: pointwise canonicity of within-derivative
witnesses is incompatible with the existence of two distinct valid witnesses
at `(E, x0)`. -/

#print axioms recovered_24
alias «helperForProposition_6_11_existsWitnessNeChainRuleCandidate_of_notPointCanonicity» := recovered_24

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
  rcases hUnequalWitnesses with ⟨L1, L2, hL1, hL2, hNe⟩
  exact hNe (hCanonicity L1 L2 hL1 hL2)

/-  Helper for Proposition 6.11: once canonicity is available for within-
derivative witnesses of `fun x => T (f x)` at `(E, x0)`, the selected
within derivative equals the chain-rule candidate witness. -/

#print axioms recovered_25
alias «helperForProposition_6_11_false_of_pointCanonicity_and_unequalWitnesses» := recovered_25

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
  exact hCanonicity _ _ hSelected hCandidate
#print axioms recovered_26
alias «helperForProposition_6_11_selectedEq_chainRuleCandidate_of_pointCanonicity» := recovered_26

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
  exact hNotCanonicity hCanonicity

/-  Helper for Proposition 6.11: if the selected within derivative and the
chain-rule candidate are both valid witnesses, then any supplied pointwise
canonicity identifies them. -/

#print axioms recovered_27
alias «helperForProposition_6_11_false_of_notPointCanonicity_and_pointCanonicity» := recovered_27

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
  exact
    helperForProposition_6_11_selectedEq_chainRuleCandidate_of_pointCanonicity
      (T := T) hSelectedAndCandidate.1 hSelectedAndCandidate.2 hCanonicity
#print axioms recovered_28
alias «helperForProposition_6_11_fderivWithin_linearMap_comp_of_selectedCandidate_and_pointCanonicity» := recovered_28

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
  exact
    helperForProposition_6_11_fderivWithin_linearMap_comp_of_pointCanonicity
      (hf := hf) (T := T) hCanonicity
#print axioms recovered_29
alias «helperForProposition_6_11_fderivWithin_linearMap_comp_residual_noncanonical_branch» := recovered_29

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
  | exact _root_.LinearMap.differentiableWithinAt_comp_and_fderivWithin
  | exact _root_.LinearMap.differentiableWithinAt_comp_and_fderivWithin (k := k) (n := n) (m := m) (E := E) (f := f) (x0 := x0) (hx0 := hx0) (hf := hf) (T := T) (hUnique := hUnique)
  | solve | apply _root_.LinearMap.differentiableWithinAt_comp_and_fderivWithin <;> assumption
  | solve | symm; apply _root_.LinearMap.differentiableWithinAt_comp_and_fderivWithin <;> assumption

#print axioms recovered_30
alias «derivative_linearMap_comp_differentiableMap» := recovered_30

lemma recovered_31
    {n : ℕ}
    {x : Fin n → ℝ → ℝ}
    (hx : ∀ j : Fin n, Differentiable ℝ (x j)) :
    Differentiable ℝ (fun t : ℝ => fun j : Fin n => x j t) := by
  first
  | exact _root_.differentiable_pi''
  | exact _root_.differentiable_pi'' (n := n) (x := x) (hx := hx)
  | solve | apply _root_.differentiable_pi'' <;> assumption
  | solve | symm; apply _root_.differentiable_pi'' <;> assumption

#print axioms recovered_31
alias «helperForProposition_6_12_gammaDifferentiable» := recovered_31

lemma recovered_32
    {n : ℕ}
    {x : Fin n → ℝ → ℝ}
    (hx : ∀ j : Fin n, Differentiable ℝ (x j)) :
    ∀ t : ℝ,
      deriv (fun s : ℝ => fun j : Fin n => x j s) t =
        fun j : Fin n => deriv (x j) t := by
  intro t
  simpa using
    (deriv_pi (x := t) (φ := fun s : ℝ => fun j : Fin n => x j s)
      (fun j => hx j t))

/-  Helper for Proposition 6.12: a continuous linear map on `ℝⁿ` applied to a
vector equals the sum of its actions on coordinate basis vectors. -/

#print axioms recovered_32
alias «helperForProposition_6_12_derivGamma_apply» := recovered_32

lemma recovered_33
    {n m : ℕ}
    (L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))
    (v : Fin n → ℝ) :
    L v =
      ∑ j : Fin n, (v j) • L (Pi.single j (1 : ℝ)) := by
  have hv :
      v = ∑ j : Fin n, (v j) • ((Pi.single j (1 : ℝ)) : Fin n → ℝ) := by
    simpa using (pi_eq_sum_univ' v)
  have hLv :
      L v =
        L (∑ j : Fin n, (v j) • ((Pi.single j (1 : ℝ)) : Fin n → ℝ)) := by
    simpa using congrArg L hv
  calc
    L v = L (∑ j : Fin n, (v j) • ((Pi.single j (1 : ℝ)) : Fin n → ℝ)) := hLv
    _ = ∑ j : Fin n, L ((v j) • ((Pi.single j (1 : ℝ)) : Fin n → ℝ)) := by
      simp
    _ = ∑ j : Fin n, (v j) • L ((Pi.single j (1 : ℝ)) : Fin n → ℝ) := by
      simp

/-  Helper for Proposition 6.12: chain-rule vector form for
`t ↦ f (γ(t))`. -/

#print axioms recovered_33
alias «helperForProposition_6_12_clmApply_eq_sumPiSingle» := recovered_33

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
  intro t
  have hγ : Differentiable ℝ (fun s : ℝ => fun j : Fin n => x j s) :=
    helperForProposition_6_12_gammaDifferentiable (hx := hx)
  have hfAt : DifferentiableAt ℝ f ((fun u : ℝ => fun j : Fin n => x j u) t) :=
    hf ((fun u : ℝ => fun j : Fin n => x j u) t)
  have hγAt : DifferentiableAt ℝ (fun s : ℝ => fun j : Fin n => x j s) t :=
    hγ t
  simpa [Function.comp] using
    (fderiv_comp_deriv (𝕜 := ℝ)
      (f := fun s : ℝ => fun j : Fin n => x j s) (x := t)
      (l := f) hfAt hγAt)

/-  Proposition 6.12 (Chain rule along a differentiable curve): let
`f : ℝⁿ → ℝᵐ` be differentiable and let `xⱼ : ℝ → ℝ` be differentiable for
`j = 1, …, n`. Define `γ(t) = (x₁(t), …, xₙ(t))`. Then `f ∘ γ` is
differentiable, and for every `t`,
`d/dt f(γ(t)) = Df(γ(t)) γ'(t) = ∑ⱼ xⱼ'(t) ∂f/∂xⱼ (γ(t))`. -/


#print axioms recovered_34
alias «helperForProposition_6_12_chainRule_vectorForm» := recovered_34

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
  | exact _root_.differentiable_comp_coordinate_curve
  | exact _root_.differentiable_comp_coordinate_curve (n := n) (m := m) (f := f) (x := x) (hf := hf) (hx := hx)
  | solve | apply _root_.differentiable_comp_coordinate_curve <;> assumption
  | solve | symm; apply _root_.differentiable_comp_coordinate_curve <;> assumption

#print axioms recovered_35
alias «chainRule_along_differentiableCurve» := recovered_35
end Section04
end Chap06



end Recovery_F_a370b642b964adea843e19b6
