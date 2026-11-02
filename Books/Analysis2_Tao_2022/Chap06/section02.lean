module

public import ReasLib.Analysis.Calculus.SubtypeDerivative
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

section Chap06
section Section02

/- Definition 6.7 (Derivative in one variable): let `E ⊆ ℝ`, `f : E → ℝ`, and
`x₀ ∈ E`. A real number `L` is the derivative of `f` at `x₀` iff
`(f x - f x₀) / (x - x₀)` tends to `L` as `x → x₀` with `x ∈ E \ {x₀}`. -/
#check (HasDerivativeInOneVariableAt :
  (E : Set ℝ) → (E → ℝ) → E → ℝ → Prop)

section
variable (E : Set ℝ) (x₀ : E)

/- Helper for Lemma 6.4: on the punctured `nhdsWithin` filter, points are
eventually different from the basepoint. -/
#check (self_mem_nhdsWithin (a := x₀) (s := {x : E | (x : ℝ) ≠ (x₀ : ℝ)}) :
  ∀ᶠ x : E in nhdsWithin (X := E) x₀ {x : E | (x : ℝ) ≠ (x₀ : ℝ)},
    (x : ℝ) ≠ (x₀ : ℝ))

end

/- Lemma 6.4: let `E ⊆ ℝ`, `f : E → ℝ`, `x₀ ∈ E` a limit point of `E`, and
`L ∈ ℝ`. Then `(f x - f x₀) / (x - x₀) → L` as `x → x₀` in `E \ {x₀}` iff
`|f x - (f x₀ + L (x - x₀))| / |x - x₀| → 0` on the same punctured domain. -/
#check (hasDerivativeInOneVariableAt_iff_tendsto_normErrorRatio_zero :
  ∀ (E : Set ℝ) (f : E → ℝ) (x₀ : E) (L : ℝ),
    (x₀ : ℝ) ∈ closure (E \ {(x₀ : ℝ)}) →
    (HasDerivativeInOneVariableAt E f x₀ L ↔
      Filter.Tendsto
        (fun x : E => |f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))| /
          |(x : ℝ) - (x₀ : ℝ)|)
        (nhdsWithin x₀ {x : E | (x : ℝ) ≠ (x₀ : ℝ)}) (nhds (0 : ℝ))))

/- Definition 6.8 (Differentiability): let `E ⊆ ℝ^n`, `f : E → ℝ^m`, and
`x₀ ∈ E` be a limit point of `E`. For a linear map `L : ℝ^n → ℝ^m`, `f` is
differentiable at `x₀` with derivative `L` when
`‖f x - (f x₀ + L (x - x₀))‖ / ‖x - x₀‖ → 0` as `x → x₀` with
`x ∈ E \ {x₀}`, using the Euclidean norm. -/
#check (HasDerivativeInSeveralVariablesAt :
  (n m : ℕ) → (E : Set (EuclideanSpace ℝ (Fin n))) →
    (E → EuclideanSpace ℝ (Fin m)) → E →
    (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) → Prop)

/-- Proposition 6.8: if `f : ℝ² → ℝ²` is given by `f(x, y) = (x^2, y^2)`, then
`f` is differentiable at `x₀ = (1, 2)` with derivative `L(x, y) = (2x, 4y)`. -/
theorem hasDerivativeInSeveralVariablesAt_coordinateSquare_at_one_two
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
  let coordinateSquare : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => (x i) ^ (2 : ℕ))
  have hfEq : f =
      (fun x : {x : EuclideanSpace ℝ (Fin 2) // x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))} =>
        coordinateSquare (x : EuclideanSpace ℝ (Fin 2))) := by
    funext p
    ext i
    fin_cases i
    · simp [coordinateSquare, hf₀]
    · simp [coordinateSquare, hf₁]
  rw [hfEq]
  apply (hasDerivativeInSeveralVariablesAt_iff_hasFDerivWithinAt
    2 2 Set.univ coordinateSquare x₀ L).2
  refine ⟨?_, ?_⟩
  · have hdense : Dense ({(x₀ : EuclideanSpace ℝ (Fin 2))}ᶜ :
        Set (EuclideanSpace ℝ (Fin 2))) := dense_compl_singleton _
    have hset : ((Set.univ : Set (EuclideanSpace ℝ (Fin 2))) \ {(x₀ : EuclideanSpace ℝ (Fin 2))}) =
        ({(x₀ : EuclideanSpace ℝ (Fin 2))}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x
      simp
    rw [hset, hdense.closure_eq]
    exact Set.mem_univ _
  · have hFDeriv : HasFDerivAt coordinateSquare (LinearMap.toContinuousLinearMap L)
        (x₀ : EuclideanSpace ℝ (Fin 2)) := by
      let φ' : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        fun i => ((2 : ℝ) * (x₀ : EuclideanSpace ℝ (Fin 2)) i) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i)
      have hφ :
          HasFDerivAt
            (fun x : EuclideanSpace ℝ (Fin 2) => (fun i : Fin 2 => (x i) ^ (2 : ℕ)))
            (ContinuousLinearMap.pi φ')
            (x₀ : EuclideanSpace ℝ (Fin 2)) := by
        refine (hasFDerivAt_pi).2 ?_
        intro i
        simpa [φ', pow_one, one_mul, smul_smul, mul_assoc] using
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt.pow (2 : ℕ) (x := (x₀ : EuclideanSpace ℝ (Fin 2))))
      have hsymm : HasFDerivAt
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
          ((fun i : Fin 2 => ((x₀ : EuclideanSpace ℝ (Fin 2)) i) ^ (2 : ℕ))) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt
      have hDerivM : HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin 2) =>
            (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => (x i) ^ (2 : ℕ)))
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi φ'))
          (x₀ : EuclideanSpace ℝ (Fin 2)) := by
        simpa [Function.comp] using! hsymm.comp (x₀ : EuclideanSpace ℝ (Fin 2)) hφ
      have hCoeff0 : (2 : ℝ) * (x₀ : EuclideanSpace ℝ (Fin 2)) 0 = 2 := by nlinarith [hx₀₀]
      have hCoeff1 : (2 : ℝ) * (x₀ : EuclideanSpace ℝ (Fin 2)) 1 = 4 := by nlinarith [hx₀₁]
      have hLext :
          (LinearMap.toContinuousLinearMap L) =
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi φ')) := by
        ext v i
        fin_cases i
        · simp [φ', hL₀, hCoeff0]
        · simp [φ', hL₁, hCoeff1]
      simpa [hLext] using! hDerivM
    exact hFDeriv.hasFDerivWithinAt

/- Lemma 6.5 (Uniqueness of derivatives): if `x₀` is an interior point of
`E ⊆ ℝⁿ` and both `L₁` and `L₂` satisfy the derivative error-ratio limit for
`f : E → ℝᵐ` at `x₀`, then the linear transformations coincide: `L₁ = L₂`. -/
#check (derivativeInSeveralVariables_unique :
  ∀ (n m : ℕ) (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : E → EuclideanSpace ℝ (Fin m)) (x₀ : E),
    (x₀ : EuclideanSpace ℝ (Fin n)) ∈ interior E →
    ∀ (L₁ L₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)),
      HasDerivativeInSeveralVariablesAt n m E f x₀ L₁ →
      HasDerivativeInSeveralVariablesAt n m E f x₀ L₂ → L₁ = L₂)

end Section02
end Chap06
