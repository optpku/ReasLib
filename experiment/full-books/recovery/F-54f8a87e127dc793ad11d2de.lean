import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section03_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_54f8a87e127dc793ad11d2de




section Chap06
section Section03

open scoped Topology

/-  Helper for Lemma 6.6: when the directional value `f' v` is zero, the theorem's
unpunctured directional-limit target follows from the established equivalence with
`f' v = 0`. -/

lemma recovered_0
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀)
    (hv0 : f' v = 0) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v)) := by
  first
  | exact _root_.helperForLemma_6_6_target_tendsto_of_zero_directionalValue
  | solve | apply _root_.helperForLemma_6_6_target_tendsto_of_zero_directionalValue <;> assumption

#print axioms recovered_0

lemma recovered_1
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀)
    (hv0 : f' v ≠ 0)
    (htarget : Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v))) :
    False := by
  first
  | exact _root_.helperForLemma_6_6_false_of_target_tendsto_of_nonzero_directionalValue
  | solve | apply _root_.helperForLemma_6_6_false_of_target_tendsto_of_nonzero_directionalValue <;> assumption

#print axioms recovered_1

lemma recovered_2
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (himp :
      HasFDerivWithinAt f f' E x₀ →
      Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v))) :
    HasFDerivWithinAt f f' E x₀ →
      f' v = 0 := by
  first
  | exact _root_.helperForLemma_6_6_target_implication_forces_directionalValue_zero
  | solve | apply _root_.helperForLemma_6_6_target_implication_forces_directionalValue_zero <;> assumption

#print axioms recovered_2

lemma recovered_3
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀)
    (hv0 : f' v ≠ 0)
    (himp :
      HasFDerivWithinAt f f' E x₀ →
      Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v))) :
    False := by
  first
  | exact _root_.helperForLemma_6_6_false_of_target_implication_nonzero
  | solve | apply _root_.helperForLemma_6_6_false_of_target_implication_nonzero <;> assumption

#print axioms recovered_3

lemma recovered_4
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀)
    (hv0 : f' v ≠ 0) :
    ¬ (HasFDerivWithinAt f f' E x₀ →
      Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v))) := by
  first
  | exact _root_.helperForLemma_6_6_no_target_implication_of_nonzero_directionalValue
  | solve | apply _root_.helperForLemma_6_6_no_target_implication_of_nonzero_directionalValue <;> assumption

#print axioms recovered_4

lemma recovered_5
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀)
    (hv0 : f' v ≠ 0) :
    (Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v))) ↔ False := by
  first
  | exact _root_.helperForLemma_6_6_target_tendsto_iff_false_of_nonzero_directionalValue
  | solve | apply _root_.helperForLemma_6_6_target_tendsto_iff_false_of_nonzero_directionalValue <;> assumption

#print axioms recovered_5

lemma recovered_6
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀) :
    (Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v))) ↔
      (f' v = 0 ∧
        Filter.Tendsto
          (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
          (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ E})
          (𝓝 (f' v))) := by
  first
  | exact _root_.helperForLemma_6_6_target_tendsto_iff_zero_and_punctured
  | solve | apply _root_.helperForLemma_6_6_target_tendsto_iff_zero_and_punctured <;> assumption

#print axioms recovered_6

lemma recovered_7
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (htargetIffZeroAndPunctured :
      (Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v))) ↔
        (f' v = 0 ∧
          Filter.Tendsto
            (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
            (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ E})
            (𝓝 (f' v))))
    (hv0 : f' v ≠ 0) :
    ¬ Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v)) := by
  first
  | exact _root_.helperForLemma_6_6_not_target_of_targetIff_zero_punctured_nonzero
  | solve | apply _root_.helperForLemma_6_6_not_target_of_targetIff_zero_punctured_nonzero <;> assumption

#print axioms recovered_7

lemma recovered_8
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀)
    (hv0 : f' v ≠ 0)
    (htarget : Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v))) :
    False := by
  first
  | exact _root_.helperForLemma_6_6_false_of_nonzero_directionalValue_and_targetClaim
  | solve | apply _root_.helperForLemma_6_6_false_of_nonzero_directionalValue_and_targetClaim <;> assumption

#print axioms recovered_8

lemma recovered_9
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀)
    (hv0 : f' v ≠ 0) :
    IsEmpty
      (Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v))) := by
  first
  | exact _root_.helperForLemma_6_6_target_tendsto_isEmpty_of_nonzero_directionalValue
  | solve | apply _root_.helperForLemma_6_6_target_tendsto_isEmpty_of_nonzero_directionalValue <;> assumption

#print axioms recovered_9

lemma recovered_10
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀)
    (hv0 : f' v ≠ 0) :
    ¬ Nonempty
      (Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v))) := by
  first
  | exact _root_.helperForLemma_6_6_target_not_nonempty_of_nonzero_value
  | solve | apply _root_.helperForLemma_6_6_target_not_nonempty_of_nonzero_value <;> assumption

#print axioms recovered_10

lemma recovered_11
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hnonempty : Nonempty
      (Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v)))) :
    f' v = 0 := by
  first
  | exact _root_.helperForLemma_6_6_target_tendsto_nonempty_forces_zero
  | solve | apply _root_.helperForLemma_6_6_target_tendsto_nonempty_forces_zero <;> assumption

#print axioms recovered_11

lemma recovered_12
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀) :
    Nonempty
      (Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v))) ↔
      f' v = 0 := by
  first
  | exact _root_.helperForLemma_6_6_target_tendsto_nonempty_iff_directionalValue_eq_zero
  | solve | apply _root_.helperForLemma_6_6_target_tendsto_nonempty_iff_directionalValue_eq_zero <;> assumption

#print axioms recovered_12

lemma recovered_13
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀) :
    IsEmpty
      (Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v))) ↔
      f' v ≠ 0 := by
  first
  | exact _root_.helperForLemma_6_6_target_tendsto_isEmpty_iff_nonzero_directionalValue
  | solve | apply _root_.helperForLemma_6_6_target_tendsto_isEmpty_iff_nonzero_directionalValue <;> assumption

#print axioms recovered_13

lemma recovered_14
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀)
    (hv0 : f' v ≠ 0) :
    Nonempty
      (Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v))) ↔
      False := by
  first
  | exact _root_.helperForLemma_6_6_target_nonempty_iff_false_of_nonzero_value
  | solve | apply _root_.helperForLemma_6_6_target_nonempty_iff_false_of_nonzero_value <;> assumption

#print axioms recovered_14

lemma recovered_15
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀)
    (hv0 : f' v ≠ 0) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ E})
      (𝓝 (f' v)) ∧
    IsEmpty
      (Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v))) := by
  first
  | exact _root_.helperForLemma_6_6_nonzero_branch_punctured_limit_and_empty_target
  | solve | apply _root_.helperForLemma_6_6_nonzero_branch_punctured_limit_and_empty_target <;> assumption

#print axioms recovered_15

theorem recovered_16
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ E})
      (𝓝 (f' v)) := by
  first
  | exact _root_.hasDirectionalDerivWithinAt_eq_fderiv
  | solve | apply _root_.hasDirectionalDerivWithinAt_eq_fderiv <;> assumption

#print axioms recovered_16

noncomputable def recovered_17 (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single j 1

/-  The difference quotient used to define the partial derivative of `f` with respect to the
`j`-th coordinate at `x₀`. -/

example : @recovered_17 = @_root_.standardBasisVectorEuclidean := rfl
#print axioms recovered_17

noncomputable def recovered_18
    {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    ℝ → EuclideanSpace ℝ (Fin m) :=
  fun t =>
    t⁻¹ • (f (x₀ + t • standardBasisVectorEuclidean n j) - f x₀)

/-  The within-`E` partial derivative notion (equation 6.u77): for `E ⊆ ℝⁿ`, ambient extension
`f : ℝⁿ → ℝᵐ` of the book map `E → ℝᵐ`, interior `x₀ ∈ E`, and coordinate `j`,
`HasPartialDerivWithinAt E f x₀ j L` records that the constrained difference quotient along `e_j`
converges to `L` as `t → 0` through nonzero values with `x₀ + t e_j ∈ E`. -/

example : @recovered_18 = @_root_.partialDifferenceQuotientWithin := rfl
#print axioms recovered_18

def recovered_19
    {n m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (j : Fin n)
    (L : EuclideanSpace ℝ (Fin m)) : Prop :=
  x₀ ∈ interior E ∧
    Filter.Tendsto
      (partialDifferenceQuotientWithin f x₀ j)
      (nhdsWithin (0 : ℝ)
        {t : ℝ |
          t ≠ 0 ∧ x₀ + t • standardBasisVectorEuclidean n j ∈ E})
      (𝓝 L)

/-  Definition 6.10: `f` is continuously differentiable on `E` if `E` consists of interior points
and for each coordinate direction `j`, there is a map `gⱼ : ℝⁿ → ℝᵐ` that is continuous on `E`
and satisfies `gⱼ x = ∂f/∂xⱼ (x)` for every `x ∈ E` in the within-`E` sense (using equation 6.u77);
the companion declarations below encode equations 6.u78–6.u80. -/

example : @recovered_19 = @_root_.HasPartialDerivWithinAt := rfl
#print axioms recovered_19

def recovered_20
    {n m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  E ⊆ interior E ∧
    ∀ j : Fin n,
      ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
        (∀ x, x ∈ E → HasPartialDerivWithinAt E f x j (g x)) ∧ ContinuousOn g E

/-  Definition 6.11: Let `E ⊆ ℝⁿ`, `f : ℝⁿ → ℝᵐ` (an ambient extension of a map on `E`), and
`x₀ ∈ E` such that for every coordinate `j` the partial derivative of `f` at `x₀` within `E`
exists. The derivative (Jacobian) matrix `Df(x₀)` is the `m × n` matrix whose `(i,j)`-entry is
`∂fᵢ/∂xⱼ (x₀)`. -/

example : @recovered_20 = @_root_.ContinuouslyDifferentiableWithinOn := rfl
#print axioms recovered_20

noncomputable def recovered_21
    {n m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hpartial : x₀ ∈ E ∧ ∀ j : Fin n,
      ∃ L : EuclideanSpace ℝ (Fin m), HasPartialDerivWithinAt E f x₀ j L) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (Classical.choose (hpartial.2 j)) i

/-  For vector-valued maps, the partial derivative in one coordinate direction is determined by
the partial derivatives of the component functions `fun x => (f x) k` (equation 6.u78). -/

example : @recovered_21 = @_root_.derivativeMatrixWithinAt := rfl
#print axioms recovered_21

theorem recovered_22
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {j : Fin n}
    {L : EuclideanSpace ℝ (Fin m)}
    :
    HasPartialDerivWithinAt E f x₀ j L ↔
    x₀ ∈ interior E ∧
      ∀ k : Fin m,
        Filter.Tendsto
          (fun t : ℝ =>
            t⁻¹ *
              (((fun x : EuclideanSpace ℝ (Fin n) => (f x) k)
                  (x₀ + t • standardBasisVectorEuclidean n j)) -
                ((fun x : EuclideanSpace ℝ (Fin n) => (f x) k) x₀)))
          (nhdsWithin (0 : ℝ)
            {t : ℝ |
              t ≠ 0 ∧ x₀ + t • standardBasisVectorEuclidean n j ∈ E})
          (𝓝 (L k)) := by
  first
  | exact _root_.hasPartialDerivWithinAt_componentwise
  | solve | apply _root_.hasPartialDerivWithinAt_componentwise <;> assumption

#print axioms recovered_22

theorem recovered_23
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀)
    (j : Fin n) :
    HasPartialDerivWithinAt E f x₀ j
      (f' (standardBasisVectorEuclidean n j)) := by
  first
  | exact _root_.hasFDerivWithinAt_hasPartialDerivWithinAt
  | solve | apply _root_.hasFDerivWithinAt_hasPartialDerivWithinAt <;> assumption

#print axioms recovered_23

theorem recovered_24
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivAt f f' x₀)
    (j : Fin n) :
    HasPartialDerivWithinAt E f x₀ j
      (f' (standardBasisVectorEuclidean n j)) := by
  first
  | exact _root_.hasFDerivAt_hasPartialDerivWithinAt
  | solve | apply _root_.hasFDerivAt_hasPartialDerivWithinAt <;> assumption

#print axioms recovered_24

theorem recovered_25
    {n m : ℕ}
    (f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    f' v = ∑ j : Fin n, v j • f' (standardBasisVectorEuclidean n j) := by
  first
  | exact _root_.fderiv_apply_eq_sum_standardBasis
  | solve | apply _root_.fderiv_apply_eq_sum_standardBasis <;> assumption

#print axioms recovered_25

theorem recovered_26
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀)
    (L : Fin n → EuclideanSpace ℝ (Fin m))
    (hpartial : ∀ j : Fin n, HasPartialDerivWithinAt E f x₀ j (L j))
    (v : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ E})
      (𝓝 (∑ j : Fin n, v j • L j)) := by
  first
  | exact _root_.hasFDerivWithinAt_directionalDeriv_eq_sum_partial
  | solve | apply _root_.hasFDerivWithinAt_directionalDeriv_eq_sum_partial <;> assumption

#print axioms recovered_26

theorem recovered_27
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ E)
    (hfd : HasFDerivWithinAt f f' E x₀)
    (Df : Matrix (Fin m) (Fin n) ℝ)
    (hDf :
      ∀ w : EuclideanSpace ℝ (Fin n),
        f' w =
          (EuclideanSpace.equiv (Fin m) ℝ).symm
            (Matrix.mulVec Df ((EuclideanSpace.equiv (Fin n) ℝ) w)))
    (v : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ E})
      (𝓝 ((EuclideanSpace.equiv (Fin m) ℝ).symm
        (Matrix.mulVec Df ((EuclideanSpace.equiv (Fin n) ℝ) v)))) ∧
      (EuclideanSpace.equiv (Fin m) ℝ).symm
        (Matrix.mulVec Df ((EuclideanSpace.equiv (Fin n) ℝ) v)) = f' v ∧
      f' v = ∑ j : Fin n, v j • f' (standardBasisVectorEuclidean n j) := by
  first
  | exact _root_.directionalDerivWithinAt_eq_jacobian_mulVec_and_sum
  | solve | apply _root_.directionalDerivWithinAt_eq_jacobian_mulVec_and_sum <;> assumption

#print axioms recovered_27
end Section03
end Chap06



end Recovery_F_54f8a87e127dc793ad11d2de
