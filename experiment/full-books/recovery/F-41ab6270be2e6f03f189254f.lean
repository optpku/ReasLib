import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section03_part1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_41ab6270be2e6f03f189254f



section Chap06
section Section03

open scoped Topology

/-  The one-sided directional difference quotient of `f` on `E` at `x₀` in direction `v`. -/

noncomputable def recovered_0
    {n m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : E → EuclideanSpace ℝ (Fin m))
    (x₀ : E)
    (v : EuclideanSpace ℝ (Fin n)) :
    ℝ → EuclideanSpace ℝ (Fin m) :=
  letI : DecidablePred (fun x : EuclideanSpace ℝ (Fin n) => x ∈ E) :=
    Classical.decPred _
  fun t =>
    if ht : ((x₀ : EuclideanSpace ℝ (Fin n)) + t • v) ∈ E then
      t⁻¹ • (f ⟨(x₀ : EuclideanSpace ℝ (Fin n)) + t • v, ht⟩ - f x₀)
    else
      0

/-  Definition 6.9: `f` is one-sided directionally differentiable at the interior point `x₀` in
the direction `v` if the limit of the difference quotient along `t → 0` with `t > 0` and
`x₀ + t v ∈ E` exists. -/

example : @recovered_0 = @_root_.oneSidedDirectionalDifferenceQuotientWithin := rfl
#print axioms recovered_0

def recovered_1
    {n m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : E → EuclideanSpace ℝ (Fin m))
    (x₀ : E)
    (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ((x₀ : EuclideanSpace ℝ (Fin n)) ∈ interior E) ∧
    ∃ L : EuclideanSpace ℝ (Fin m),
      Filter.Tendsto (oneSidedDirectionalDifferenceQuotientWithin E f x₀ v)
        (nhdsWithin (0 : ℝ)
          {t : ℝ | 0 < t ∧ ((x₀ : EuclideanSpace ℝ (Fin n)) + t • v) ∈ E})
        (𝓝 L)

/-  The one-sided directional derivative `Dᵥ f(x₀)` as the limit value, assuming the directional
derivative exists in the sense of one-sided directional differentiability. -/

example : @recovered_1 = @_root_.oneSidedDirectionallyDifferentiableWithinAt := rfl
#print axioms recovered_1

noncomputable def recovered_2
    {n m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : E → EuclideanSpace ℝ (Fin m))
    (x₀ : E)
    (v : EuclideanSpace ℝ (Fin n))
    (h : oneSidedDirectionallyDifferentiableWithinAt E f x₀ v) :
    EuclideanSpace ℝ (Fin m) :=
  Classical.choose h.2

/-  Helper for Lemma 6.6: if `x₀` is an interior point of `E`, then `t = 0` belongs to the
directional-constraint set `{t | x₀ + t • v ∈ E}`. -/

example : @recovered_2 = @_root_.oneSidedDirectionalDerivWithin := rfl
#print axioms recovered_2

lemma recovered_3
    {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E) :
    (0 : ℝ) ∈ {t : ℝ | x₀ + t • v ∈ E} := by
  first
  | exact _root_.helperForLemma_6_6_zero_mem_directionConstraint
  | solve | apply _root_.helperForLemma_6_6_zero_mem_directionConstraint <;> assumption

#print axioms recovered_3

lemma recovered_4
    {m : ℕ}
    {s : Set ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin m)}
    {L : EuclideanSpace ℝ (Fin m)}
    (hs : (0 : ℝ) ∈ s)
    (hlim : Filter.Tendsto g (nhdsWithin (0 : ℝ) s) (𝓝 L)) :
    g 0 = L := by
  first
  | exact _root_.helperForLemma_6_6_tendsto_nhdsWithin_zero_forces_value
  | solve | apply _root_.helperForLemma_6_6_tendsto_nhdsWithin_zero_forces_value <;> assumption

#print axioms recovered_4

lemma recovered_5
    {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ v : EuclideanSpace ℝ (Fin n)} :
    (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀)) 0 = 0 := by
  first
  | exact _root_.helperForLemma_6_6_differenceQuotient_valueAtZero
  | solve | apply _root_.helperForLemma_6_6_differenceQuotient_valueAtZero <;> assumption

#print axioms recovered_5

lemma recovered_6
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ interior E)
    (hlim : Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v))) :
    f' v = 0 := by
  first
  | exact _root_.helperForLemma_6_6_unpunctured_limit_forces_zero
  | solve | apply _root_.helperForLemma_6_6_unpunctured_limit_forces_zero <;> assumption

#print axioms recovered_6

lemma recovered_7
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ interior E)
    (hv : f' v ≠ 0) :
    ¬ Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v)) := by
  first
  | exact _root_.helperForLemma_6_6_no_unpunctured_limit_of_ne_zero
  | solve | apply _root_.helperForLemma_6_6_no_unpunctured_limit_of_ne_zero <;> assumption

#print axioms recovered_7

lemma recovered_8
    {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivWithinAt
      (fun x : EuclideanSpace ℝ (Fin n) => x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      x₀ := by
  first
  | exact _root_.helperForLemma_6_6_id_hasFDerivWithinAt_univ
  | solve | apply _root_.helperForLemma_6_6_id_hasFDerivWithinAt_univ <;> assumption

#print axioms recovered_8

lemma recovered_9
    {n : ℕ}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    {t : ℝ}
    (ht : t ≠ 0) :
    t⁻¹ • ((fun x : EuclideanSpace ℝ (Fin n) => x) (x₀ + t • v) -
      (fun x : EuclideanSpace ℝ (Fin n) => x) x₀) = v := by
  first
  | exact _root_.helperForLemma_6_6_identity_differenceQuotient_of_ne_zero
  | solve | apply _root_.helperForLemma_6_6_identity_differenceQuotient_of_ne_zero <;> assumption

#print axioms recovered_9

lemma recovered_10
    {n : ℕ}
    {x₀ v : EuclideanSpace ℝ (Fin n)} :
    Filter.Tendsto
      (fun t : ℝ =>
        t⁻¹ • ((fun x : EuclideanSpace ℝ (Fin n) => x) (x₀ + t • v) -
          (fun x : EuclideanSpace ℝ (Fin n) => x) x₀))
      (𝓝[≠] (0 : ℝ))
      (𝓝 v) := by
  first
  | exact _root_.helperForLemma_6_6_identity_punctured_directional_limit
  | solve | apply _root_.helperForLemma_6_6_identity_punctured_directional_limit <;> assumption

#print axioms recovered_10

lemma recovered_11
    {n : ℕ}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    (hv : v ≠ 0) :
    ¬ Filter.Tendsto
      (fun t : ℝ =>
        t⁻¹ • ((fun x : EuclideanSpace ℝ (Fin n) => x) (x₀ + t • v) -
          (fun x : EuclideanSpace ℝ (Fin n) => x) x₀))
      (nhdsWithin (0 : ℝ)
        {t : ℝ | x₀ + t • v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))})
      (𝓝 ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v)) := by
  first
  | exact _root_.helperForLemma_6_6_unpunctured_identity_limit_impossible
  | solve | apply _root_.helperForLemma_6_6_unpunctured_identity_limit_impossible <;> assumption

#print axioms recovered_11

lemma recovered_12
    {n : ℕ}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    (hv : v ≠ 0) :
    ∃ hfd : HasFDerivWithinAt
      (fun x : EuclideanSpace ℝ (Fin n) => x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      x₀,
      ¬ Filter.Tendsto
        (fun t : ℝ =>
          t⁻¹ • ((fun x : EuclideanSpace ℝ (Fin n) => x) (x₀ + t • v) -
            (fun x : EuclideanSpace ℝ (Fin n) => x) x₀))
        (nhdsWithin (0 : ℝ)
          {t : ℝ | x₀ + t • v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))})
        (𝓝 ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v)) := by
  first
  | exact _root_.helperForLemma_6_6_identity_counterexample_data
  | solve | apply _root_.helperForLemma_6_6_identity_counterexample_data <;> assumption

#print axioms recovered_12

lemma recovered_13 :
    ((EuclideanSpace.single ⟨0, by decide⟩ (1 : ℝ)) : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
  first
  | exact _root_.helperForLemma_6_6_standardBasisVector_finOne_ne_zero
  | solve | apply _root_.helperForLemma_6_6_standardBasisVector_finOne_ne_zero <;> assumption

#print axioms recovered_13

lemma recovered_14 :
    ∃ x₀ v : EuclideanSpace ℝ (Fin 1),
      ¬ Filter.Tendsto
        (fun t : ℝ =>
          t⁻¹ • ((fun x : EuclideanSpace ℝ (Fin 1) => x) (x₀ + t • v) -
            (fun x : EuclideanSpace ℝ (Fin 1) => x) x₀))
        (nhdsWithin (0 : ℝ)
          {t : ℝ | x₀ + t • v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))})
        (𝓝 ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) v)) := by
  first
  | exact _root_.helperForLemma_6_6_unpunctured_identity_counterexample_finOne
  | solve | apply _root_.helperForLemma_6_6_unpunctured_identity_counterexample_finOne <;> assumption

#print axioms recovered_14

lemma recovered_15 :
    ∃ x₀ v : EuclideanSpace ℝ (Fin 1),
      Filter.Tendsto
        (fun t : ℝ =>
          t⁻¹ • ((fun x : EuclideanSpace ℝ (Fin 1) => x) (x₀ + t • v) -
            (fun x : EuclideanSpace ℝ (Fin 1) => x) x₀))
        (𝓝[≠] (0 : ℝ))
        (𝓝 v) ∧
      ¬ Filter.Tendsto
        (fun t : ℝ =>
          t⁻¹ • ((fun x : EuclideanSpace ℝ (Fin 1) => x) (x₀ + t • v) -
            (fun x : EuclideanSpace ℝ (Fin 1) => x) x₀))
        (nhdsWithin (0 : ℝ)
          {t : ℝ | x₀ + t • v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))})
        (𝓝 v) := by
  first
  | exact _root_.helperForLemma_6_6_finOne_punctured_and_unpunctured
  | solve | apply _root_.helperForLemma_6_6_finOne_punctured_and_unpunctured <;> assumption

#print axioms recovered_15

lemma recovered_16
    {n : ℕ}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    (hlim : Filter.Tendsto
      (fun t : ℝ =>
        t⁻¹ • ((fun x : EuclideanSpace ℝ (Fin n) => x) (x₀ + t • v) -
          (fun x : EuclideanSpace ℝ (Fin n) => x) x₀))
      (nhdsWithin (0 : ℝ)
        {t : ℝ | x₀ + t • v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))})
      (𝓝 ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v))) :
    v = 0 := by
  first
  | exact _root_.helperForLemma_6_6_identity_unpunctured_limit_forces_direction_zero
  | solve | apply _root_.helperForLemma_6_6_identity_unpunctured_limit_forces_direction_zero <;> assumption

#print axioms recovered_16

lemma recovered_17
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ interior E)
    (hfd : HasFDerivWithinAt f f' E x₀) :
    HasFDerivAt f f' x₀ := by
  first
  | exact _root_.helperForLemma_6_6_hasFDerivAt_of_hasFDerivWithinAt_interior
  | solve | apply _root_.helperForLemma_6_6_hasFDerivAt_of_hasFDerivWithinAt_interior <;> assumption

#print axioms recovered_17

lemma recovered_18
    {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfdAt : HasFDerivAt f f' x₀) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (f' v)) := by
  first
  | exact _root_.helperForLemma_6_6_tendsto_directionalQuotient_on_punctured_nhds
  | solve | apply _root_.helperForLemma_6_6_tendsto_directionalQuotient_on_punctured_nhds <;> assumption

#print axioms recovered_18

lemma recovered_19
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hpunctured : Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (f' v))) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ E})
      (𝓝 (f' v)) := by
  first
  | exact _root_.helperForLemma_6_6_mono_to_constrainted_punctured_filter
  | solve | apply _root_.helperForLemma_6_6_mono_to_constrainted_punctured_filter <;> assumption

#print axioms recovered_19

lemma recovered_20
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ interior E)
    (hfd : HasFDerivWithinAt f f' E x₀) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ E})
      (𝓝 (f' v)) := by
  first
  | exact _root_.helperForLemma_6_6_punctured_directional_limit_of_hasFDerivWithinAt
  | solve | apply _root_.helperForLemma_6_6_punctured_directional_limit_of_hasFDerivWithinAt <;> assumption

#print axioms recovered_20

lemma recovered_21
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ interior E)
    (hfd : HasFDerivWithinAt f f' E x₀) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ E})
      (𝓝 (f' v)) := by
  first
  | exact _root_.helperForLemma_6_6_hasDirectionalDerivWithinAt_eq_fderiv_punctured
  | solve | apply _root_.helperForLemma_6_6_hasDirectionalDerivWithinAt_eq_fderiv_punctured <;> assumption

#print axioms recovered_21

lemma recovered_22
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ interior E)
    (hfd : HasFDerivWithinAt f f' E x₀) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ E})
      (𝓝 (f' v)) := by
  first
  | exact _root_.helperForLemma_6_6_hasDirectionalDerivWithinAt_eq_fderiv_corrected
  | solve | apply _root_.helperForLemma_6_6_hasDirectionalDerivWithinAt_eq_fderiv_corrected <;> assumption

#print axioms recovered_22

lemma recovered_23
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ interior E)
    (hclaim : Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v))) :
    f' v = 0 := by
  first
  | exact _root_.helperForLemma_6_6_target_claim_forces_zero
  | solve | apply _root_.helperForLemma_6_6_target_claim_forces_zero <;> assumption

#print axioms recovered_23

lemma recovered_24
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ interior E)
    (hv0 : f' v ≠ 0) :
    ¬ Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v)) := by
  first
  | exact _root_.helperForLemma_6_6_nonzero_directionalValue_precludes_unpunctured_target
  | solve | apply _root_.helperForLemma_6_6_nonzero_directionalValue_precludes_unpunctured_target <;> assumption

#print axioms recovered_24

lemma recovered_25
    {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E) :
    {t : ℝ | x₀ + t • v ∈ E} =
      insert (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ E} := by
  first
  | exact _root_.helperForLemma_6_6_directionConstraint_eq_insert_zero_punctured
  | solve | apply _root_.helperForLemma_6_6_directionConstraint_eq_insert_zero_punctured <;> assumption

#print axioms recovered_25

lemma recovered_26
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ interior E)
    (hpunctured : Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ E})
      (𝓝 (f' v)))
    (hv0 : f' v = 0) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v)) := by
  first
  | exact _root_.helperForLemma_6_6_unpunctured_limit_of_punctured_zero_value
  | solve | apply _root_.helperForLemma_6_6_unpunctured_limit_of_punctured_zero_value <;> assumption

#print axioms recovered_26

lemma recovered_27
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ interior E)
    (hpunctured : Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ E})
      (𝓝 (f' v))) :
    (Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v))) ↔
      f' v = 0 := by
  first
  | exact _root_.helperForLemma_6_6_unpunctured_limit_iff_zero_of_punctured_limit
  | solve | apply _root_.helperForLemma_6_6_unpunctured_limit_iff_zero_of_punctured_limit <;> assumption

#print axioms recovered_27

lemma recovered_28 :
    ∃ (E : Set (EuclideanSpace ℝ (Fin 1)))
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x₀ v : EuclideanSpace ℝ (Fin 1))
      (f' : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      x₀ ∈ interior E ∧
      HasFDerivWithinAt f f' E x₀ ∧
      ¬ Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v)) := by
  first
  | exact _root_.helperForLemma_6_6_explicit_unpunctured_counterexample_data
  | solve | apply _root_.helperForLemma_6_6_explicit_unpunctured_counterexample_data <;> assumption

#print axioms recovered_28

lemma recovered_29 :
    ∃ (E : Set (EuclideanSpace ℝ (Fin 1)))
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x₀ v : EuclideanSpace ℝ (Fin 1))
      (f' : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      x₀ ∈ interior E ∧
      HasFDerivWithinAt f f' E x₀ ∧
      f' v ≠ 0 ∧
      ¬ Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v)) := by
  first
  | exact _root_.helperForLemma_6_6_explicit_nonzero_counterexample_data
  | solve | apply _root_.helperForLemma_6_6_explicit_nonzero_counterexample_data <;> assumption

#print axioms recovered_29

lemma recovered_30 :
    ¬ (∀ {n m : ℕ}
      {E : Set (EuclideanSpace ℝ (Fin n))}
      {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
      {x₀ : EuclideanSpace ℝ (Fin n)}
      (hx₀ : x₀ ∈ interior E)
      {v : EuclideanSpace ℝ (Fin n)}
      {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)},
      HasFDerivWithinAt f f' E x₀ →
      Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v))) := by
  first
  | exact _root_.helperForLemma_6_6_unpunctured_universal_claim_false
  | solve | apply _root_.helperForLemma_6_6_unpunctured_universal_claim_false <;> assumption

#print axioms recovered_30

lemma recovered_31 :
    ¬ (∀ {n m : ℕ}
      {E : Set (EuclideanSpace ℝ (Fin n))}
      {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
      {x₀ : EuclideanSpace ℝ (Fin n)}
      (hx₀ : x₀ ∈ interior E)
      {v : EuclideanSpace ℝ (Fin n)}
      {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)},
      HasFDerivWithinAt f f' E x₀ →
      f' v ≠ 0 →
      Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v))) := by
  first
  | exact _root_.helperForLemma_6_6_unpunctured_nonzero_directional_universal_claim_false
  | solve | apply _root_.helperForLemma_6_6_unpunctured_nonzero_directional_universal_claim_false <;> assumption

#print axioms recovered_31

lemma recovered_32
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
      f' v = 0 := by
  first
  | exact _root_.helperForLemma_6_6_target_tendsto_iff_directionalValue_eq_zero
  | solve | apply _root_.helperForLemma_6_6_target_tendsto_iff_directionalValue_eq_zero <;> assumption

#print axioms recovered_32

lemma recovered_33
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀)
    (hv0 : f' v ≠ 0) :
    ¬ Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v)) := by
  first
  | exact _root_.helperForLemma_6_6_not_target_tendsto_of_nonzero_directionalValue
  | solve | apply _root_.helperForLemma_6_6_not_target_tendsto_of_nonzero_directionalValue <;> assumption

#print axioms recovered_33

lemma recovered_34
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀) :
    (¬ Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v))) ↔
      f' v ≠ 0 := by
  first
  | exact _root_.helperForLemma_6_6_not_target_tendsto_iff_nonzero_directionalValue
  | solve | apply _root_.helperForLemma_6_6_not_target_tendsto_iff_nonzero_directionalValue <;> assumption

#print axioms recovered_34

lemma recovered_35
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hall : ∀ w : EuclideanSpace ℝ (Fin n),
      Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • w) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • w ∈ E})
        (𝓝 (f' w))) :
    f' = 0 := by
  first
  | exact _root_.helperForLemma_6_6_all_unpunctured_targets_force_zero_fderiv
  | solve | apply _root_.helperForLemma_6_6_all_unpunctured_targets_force_zero_fderiv <;> assumption

#print axioms recovered_35

lemma recovered_36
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
  | exact _root_.helperForLemma_6_6_target_proof_contradicts_nonzero_directionalValue
  | solve | apply _root_.helperForLemma_6_6_target_proof_contradicts_nonzero_directionalValue <;> assumption

#print axioms recovered_36

lemma recovered_37
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (htargetIffZero :
      (Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v))) ↔
        f' v = 0)
    (hv0 : f' v ≠ 0) :
    ¬ Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v)) := by
  first
  | exact _root_.helperForLemma_6_6_not_target_of_targetIff_directionalValue_eq_zero
  | solve | apply _root_.helperForLemma_6_6_not_target_of_targetIff_directionalValue_eq_zero <;> assumption

#print axioms recovered_37

lemma recovered_38
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (htargetIffZero :
      (Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
        (𝓝 (f' v))) ↔
        f' v = 0)
    (hv0 : f' v ≠ 0) :
    (Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | x₀ + t • v ∈ E})
      (𝓝 (f' v))) ↔
      False := by
  first
  | exact _root_.helperForLemma_6_6_targetIffFalse_of_targetIffZero_nonzero
  | solve | apply _root_.helperForLemma_6_6_targetIffFalse_of_targetIffZero_nonzero <;> assumption

#print axioms recovered_38

lemma recovered_39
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
      (𝓝 (f' v))) ↔
      False := by
  first
  | exact _root_.helperForLemma_6_6_targetIffFalse_of_nonzero_directionalValue
  | solve | apply _root_.helperForLemma_6_6_targetIffFalse_of_nonzero_directionalValue <;> assumption

#print axioms recovered_39
end Section03
end Chap06



end Recovery_F_41ab6270be2e6f03f189254f
