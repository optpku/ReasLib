import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section02
import ReasLib.Analysis.Calculus.SubtypeDerivative
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a1b42e6a4a4e21672df8e555



section Chap06
section Section02

                                                                              
                                                                
                                                                          

def recovered_0
    (E : Set ℝ) (f : E → ℝ) (x₀ : E) (L : ℝ) : Prop :=
  Filter.Tendsto
    (fun x : E => (f x - f x₀) / ((x : ℝ) - (x₀ : ℝ)))
    (nhdsWithin x₀ {x : E | (x : ℝ) ≠ (x₀ : ℝ)})
    (nhds L)

                                                                   
                                                                        

example : @recovered_0 = (by first | exact @_root_.HasDerivativeInOneVariableAt | (apply _root_.HasDerivativeInOneVariableAt <;> assumption) | (intros; apply _root_.HasDerivativeInOneVariableAt <;> assumption)) := rfl
#print axioms recovered_0
abbrev HasDerivativeInOneVariableAt
    (E : Set ℝ) (f : E → ℝ) (x₀ : E) (L : ℝ) : Prop :=
  Filter.Tendsto
    (fun x : E => (f x - f x₀) / ((x : ℝ) - (x₀ : ℝ)))
    (nhdsWithin x₀ {x : E | (x : ℝ) ≠ (x₀ : ℝ)})
    (nhds L)

                                                                   
                                                                        

lemma recovered_1
    (E : Set ℝ) (f : E → ℝ) (x₀ : E) (L : ℝ)
    (x : E) (hx : (x : ℝ) ≠ (x₀ : ℝ)) :
    |f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))| /
        |(x : ℝ) - (x₀ : ℝ)| =
      |((f x - f x₀) / ((x : ℝ) - (x₀ : ℝ))) - L| := by
  set d : ℝ := (x : ℝ) - (x₀ : ℝ)
  have hd : d ≠ 0 := by
    exact sub_ne_zero.mpr hx
  calc
    |f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))| / |(x : ℝ) - (x₀ : ℝ)|
        = |(f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))) /
            ((x : ℝ) - (x₀ : ℝ))| := by
          rw [← abs_div]
    _ = |((f x - f x₀) / ((x : ℝ) - (x₀ : ℝ))) - L| := by
          congr 1
          field_simp [hd, d]
          ring
#print axioms recovered_1
alias «helperForLemma_6_4_pointwise_absErrorRatio_eq_absQuotientSub» := recovered_1

lemma recovered_2
    (E : Set ℝ) (x₀ : E) :
    ∀ᶠ x : E in nhdsWithin (X := E) x₀ {x : E | (x : ℝ) ≠ (x₀ : ℝ)},
      (x : ℝ) ≠ (x₀ : ℝ) := by
  first
  | exact _root_.self_mem_nhdsWithin
  | exact _root_.self_mem_nhdsWithin (E := E) (x₀ := x₀)
  | solve | apply _root_.self_mem_nhdsWithin <;> assumption
  | solve | symm; apply _root_.self_mem_nhdsWithin <;> assumption

#print axioms recovered_2
alias «helperForLemma_6_4_eventually_ne_basepoint_on_puncturedFilter» := recovered_2

lemma recovered_3
    (E : Set ℝ) (f : E → ℝ) (x₀ : E) (L : ℝ) :
    (fun x : E =>
      |f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))| /
        |(x : ℝ) - (x₀ : ℝ)|)
      =ᶠ[nhdsWithin x₀ {x : E | (x : ℝ) ≠ (x₀ : ℝ)}]
    (fun x : E => |((f x - f x₀) / ((x : ℝ) - (x₀ : ℝ))) - L|) := by
  filter_upwards [helperForLemma_6_4_eventually_ne_basepoint_on_puncturedFilter E x₀] with x hx
  simpa using helperForLemma_6_4_pointwise_absErrorRatio_eq_absQuotientSub E f x₀ L x hx
#print axioms recovered_3
alias «helperForLemma_6_4_eventuallyEq_errorRatio_absSubForm» := recovered_3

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
  | exact _root_.hasDerivativeInOneVariableAt_iff_tendsto_normErrorRatio_zero (E := E) (f := f) (x₀ := x₀) (L := L) (hlimit := hlimit)
  | solve | apply _root_.hasDerivativeInOneVariableAt_iff_tendsto_normErrorRatio_zero <;> assumption
  | solve | symm; apply _root_.hasDerivativeInOneVariableAt_iff_tendsto_normErrorRatio_zero <;> assumption

#print axioms recovered_4
alias «hasDerivativeInOneVariableAt_iff_tendsto_normErrorRatio_zero» := recovered_4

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

                                                                                               

example : @recovered_5 = (by first | exact @_root_.HasDerivativeInSeveralVariablesAt | (apply _root_.HasDerivativeInSeveralVariablesAt <;> assumption) | (intros; apply _root_.HasDerivativeInSeveralVariablesAt <;> assumption)) := rfl
#print axioms recovered_5
abbrev HasDerivativeInSeveralVariablesAt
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

                                                                                               

lemma recovered_6
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    x₀ ∈ closure ((Set.univ : Set (EuclideanSpace ℝ (Fin 2))) \ {x₀}) := by
  have hdense : Dense ({x₀}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := dense_compl_singleton x₀
  have hclosure : closure ({x₀}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) = Set.univ := hdense.closure_eq
  have hmem : x₀ ∈ closure ({x₀}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [hclosure]
  have hset :
      ((Set.univ : Set (EuclideanSpace ℝ (Fin 2))) \ {x₀}) =
        ({x₀}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp
  simpa [hset] using hmem

/-  Helper for Proposition 6.8: the map `f` agrees with the coordinate-square formula. -/

#print axioms recovered_6
alias «helperForProposition_6_8_memClosure_univ_diff_singleton» := recovered_6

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
  ext i
  fin_cases i
  · simp [hf₀]
  · simp [hf₁]
#print axioms recovered_7
alias «helperForProposition_6_8_f_eq_coordinateSquare_onSubtypeUniv» := recovered_7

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
  let φ' : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun i => ((2 : ℝ) * x₀ i) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i)
  have hφ :
      HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 2) => (fun i : Fin 2 => (x i) ^ (2 : ℕ)))
        (ContinuousLinearMap.pi φ')
        x₀ := by
    refine (hasFDerivAt_pi).2 ?_
    intro i
    simpa [φ', pow_one, one_mul, smul_smul, mul_assoc] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt.pow (2 : ℕ) (x := x₀))
  have hsymm : HasFDerivAt
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
      ((fun i : Fin 2 => (x₀ i) ^ (2 : ℕ))) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt
  have hDerivM : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => (x i) ^ (2 : ℕ)))
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi φ'))
      x₀ := by
    simpa [Function.comp] using hsymm.comp x₀ hφ
  have hCoeff0 : (2 : ℝ) * x₀ 0 = 2 := by nlinarith [hx₀₀]
  have hCoeff1 : (2 : ℝ) * x₀ 1 = 4 := by nlinarith [hx₀₁]
  have hLext :
      (LinearMap.toContinuousLinearMap L) =
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi φ')) := by
    ext v i
    fin_cases i
    · simp [φ', hL₀, hCoeff0]
    · simp [φ', hL₁, hCoeff1]
  simpa [hLext] using hDerivM

/-  Helper for Proposition 6.8: the linearization error ratio tends to `0` on punctured neighborhoods in the ambient space. -/

#print axioms recovered_8
alias «helperForProposition_6_8_hasFDerivAt_coordinateSquare_at_x0» := recovered_8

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
  have hLittle :
      (fun x : EuclideanSpace ℝ (Fin 2) =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => (x i) ^ (2 : ℕ)) -
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => (x₀ i) ^ (2 : ℕ)) +
            L (x - x₀)))
        =o[nhds x₀]
      (fun x : EuclideanSpace ℝ (Fin 2) => x - x₀) := by
    simpa [LinearMap.map_sub, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hFDeriv.isLittleO
  have hLittleWithin :
      (fun x : EuclideanSpace ℝ (Fin 2) =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => (x i) ^ (2 : ℕ)) -
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => (x₀ i) ^ (2 : ℕ)) +
            L (x - x₀)))
        =o[nhdsWithin x₀ {x : EuclideanSpace ℝ (Fin 2) | x ≠ x₀}]
      (fun x : EuclideanSpace ℝ (Fin 2) => x - x₀) :=
    hLittle.mono nhdsWithin_le_nhds
  have hNormLittle :
      (fun x : EuclideanSpace ℝ (Fin 2) =>
        ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => (x i) ^ (2 : ℕ)) -
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => (x₀ i) ^ (2 : ℕ)) +
              L (x - x₀))‖)
        =o[nhdsWithin x₀ {x : EuclideanSpace ℝ (Fin 2) | x ≠ x₀}]
      (fun x : EuclideanSpace ℝ (Fin 2) => x - x₀) :=
    hLittleWithin.norm_left
  have hNormNormLittle :
      (fun x : EuclideanSpace ℝ (Fin 2) =>
        ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => (x i) ^ (2 : ℕ)) -
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => (x₀ i) ^ (2 : ℕ)) +
              L (x - x₀))‖)
        =o[nhdsWithin x₀ {x : EuclideanSpace ℝ (Fin 2) | x ≠ x₀}]
      (fun x : EuclideanSpace ℝ (Fin 2) => ‖x - x₀‖) :=
    hNormLittle.norm_right
  simpa using hNormNormLittle.tendsto_div_nhds_zero

/-  Helper for Proposition 6.8: punctured neighborhood filters on `Subtype univ` agree with the ambient punctured filter via coercion. -/

#print axioms recovered_9
alias «helperForProposition_6_8_tendsto_errorRatio_on_puncturedAmbient» := recovered_9

lemma recovered_10
    (x₀ : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))}) :
    nhdsWithin x₀ {x : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))} | x ≠ x₀} =
      Filter.comap (fun x : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))} =>
        (x : EuclideanSpace ℝ (Fin 2)))
        (nhdsWithin (x₀ : EuclideanSpace ℝ (Fin 2))
          {x : EuclideanSpace ℝ (Fin 2) | x ≠ (x₀ : EuclideanSpace ℝ (Fin 2))}) := by
  have hImage :
      (Subtype.val ''
        ({x : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))} | x ≠ x₀})) =
      ({x : EuclideanSpace ℝ (Fin 2) | x ≠ (x₀ : EuclideanSpace ℝ (Fin 2))}) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      intro hEq
      exact hy (Subtype.ext hEq)
    · intro hx
      have hxUniv : x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := by
        simp
      let xSub : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))} :=
        ⟨x, hxUniv⟩
      have hx' : xSub ≠ x₀ := by
        intro hSub
        exact hx (congrArg Subtype.val hSub)
      exact ⟨xSub, hx', rfl⟩
  simpa [hImage] using
    (nhdsWithin_subtype
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      x₀
      ({x : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))} | x ≠ x₀}))
#print axioms recovered_10
alias «helperForProposition_6_8_nhdsWithin_puncturedSubtypeUniv_eq_comap» := recovered_10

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
  | exact _root_.hasDerivativeInSeveralVariablesAt_coordinateSquare_at_one_two (x₀ := x₀) (hx₀₀ := hx₀₀) (hx₀₁ := hx₀₁) (f := f) (hf₀ := hf₀) (hf₁ := hf₁) (L := L) (hL₀ := hL₀) (hL₁ := hL₁)
  | solve | apply _root_.hasDerivativeInSeveralVariablesAt_coordinateSquare_at_one_two <;> assumption
  | solve | symm; apply _root_.hasDerivativeInSeveralVariablesAt_coordinateSquare_at_one_two <;> assumption

#print axioms recovered_11
alias «hasDerivativeInSeveralVariablesAt_coordinateSquare_at_one_two» := recovered_11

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
alias «derivativeInSeveralVariables_unique» := recovered_12
end Section02
end Chap06



end Recovery_F_a1b42e6a4a4e21672df8e555
