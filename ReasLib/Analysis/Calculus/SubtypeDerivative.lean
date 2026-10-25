/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-- A scalar is a derivative of a real function on a set subtype when the
punctured difference quotients converge to that scalar. -/
def HasDerivativeInOneVariableAt
    (E : Set ℝ) (f : E → ℝ) (x₀ : E) (L : ℝ) : Prop :=
  Filter.Tendsto
    (fun x : E => (f x - f x₀) / ((x : ℝ) - (x₀ : ℝ)))
    (nhdsWithin x₀ {x : E | (x : ℝ) ≠ (x₀ : ℝ)})
    (nhds L)

/-- At a limit point of a real domain, convergence of the difference quotient
to a scalar is equivalent to vanishing normalized absolute linearization error. -/
lemma hasDerivativeInOneVariableAt_iff_tendsto_normErrorRatio_zero
    (E : Set ℝ) (f : E → ℝ) (x₀ : E) (L : ℝ)
    (hlimit : (x₀ : ℝ) ∈ closure (E \ {(x₀ : ℝ)})) :
    HasDerivativeInOneVariableAt E f x₀ L ↔
      Filter.Tendsto
        (fun x : E =>
          |f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))| /
            |(x : ℝ) - (x₀ : ℝ)|)
        (nhdsWithin x₀ {x : E | (x : ℝ) ≠ (x₀ : ℝ)})
        (nhds (0 : ℝ)) := by
  let punctured : Set E := {x : E | (x : ℝ) ≠ (x₀ : ℝ)}
  let quotient : E → ℝ := fun x => (f x - f x₀) / ((x : ℝ) - (x₀ : ℝ))
  let errorRatio : E → ℝ :=
    fun x =>
      |f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))| /
        |(x : ℝ) - (x₀ : ℝ)|
  have hEventualEq :
      errorRatio =ᶠ[nhdsWithin x₀ punctured]
        (fun x : E => |quotient x - L|) := by
    filter_upwards [self_mem_nhdsWithin (a := x₀) (s := punctured)] with x hx
    change (x : ℝ) ≠ (x₀ : ℝ) at hx
    change |f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))| /
        |(x : ℝ) - (x₀ : ℝ)| =
      |((f x - f x₀) / ((x : ℝ) - (x₀ : ℝ))) - L|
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
  constructor
  · intro hDeriv
    have hQuotient :
        Filter.Tendsto quotient (nhdsWithin x₀ punctured) (nhds L) := by
      simpa [HasDerivativeInOneVariableAt, punctured, quotient] using hDeriv
    have hNormSub :
        Filter.Tendsto (fun x : E => ‖quotient x - L‖)
          (nhdsWithin x₀ punctured) (nhds (0 : ℝ)) := by
      exact (tendsto_iff_norm_sub_tendsto_zero).1 hQuotient
    have hAbsSub :
        Filter.Tendsto (fun x : E => |quotient x - L|)
          (nhdsWithin x₀ punctured) (nhds (0 : ℝ)) := by
      simpa [Real.norm_eq_abs] using hNormSub
    have hErrorRatio :
        Filter.Tendsto errorRatio (nhdsWithin x₀ punctured) (nhds (0 : ℝ)) := by
      exact Filter.Tendsto.congr' hEventualEq.symm hAbsSub
    simpa [punctured, errorRatio] using hErrorRatio
  · intro hError
    have hErrorRatio :
        Filter.Tendsto errorRatio (nhdsWithin x₀ punctured) (nhds (0 : ℝ)) := by
      simpa [punctured, errorRatio] using hError
    have hAbsSub :
        Filter.Tendsto (fun x : E => |quotient x - L|)
          (nhdsWithin x₀ punctured) (nhds (0 : ℝ)) := by
      exact Filter.Tendsto.congr' hEventualEq hErrorRatio
    have hNormSub :
        Filter.Tendsto (fun x : E => ‖quotient x - L‖)
          (nhdsWithin x₀ punctured) (nhds (0 : ℝ)) := by
      simpa [Real.norm_eq_abs] using hAbsSub
    have hQuotient :
        Filter.Tendsto quotient (nhdsWithin x₀ punctured) (nhds L) := by
      exact (tendsto_iff_norm_sub_tendsto_zero).2 hNormSub
    simpa [HasDerivativeInOneVariableAt, punctured, quotient] using hQuotient

/-- A linear map is a derivative of a Euclidean-valued function on a set subtype
when the basepoint is a limit point of the punctured domain and the normalized
linearization error tends to zero along punctured subtype neighborhoods. -/
def HasDerivativeInSeveralVariablesAt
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

/-- For an ambient Euclidean function restricted to a set, the subtype derivative
condition is equivalent to being a limit point of the punctured set together with
having the corresponding continuous Fréchet derivative within the set. -/
theorem hasDerivativeInSeveralVariablesAt_iff_hasFDerivWithinAt
    (n m : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : E)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    HasDerivativeInSeveralVariablesAt n m E (fun x : E => g x) x₀ L ↔
      ((x₀ : EuclideanSpace ℝ (Fin n)) ∈ closure (E \ {(x₀ : EuclideanSpace ℝ (Fin n))})) ∧
        HasFDerivWithinAt g (LinearMap.toContinuousLinearMap L) E
          (x₀ : EuclideanSpace ℝ (Fin n)) := by
  let θ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x =>
      ‖x - (x₀ : EuclideanSpace ℝ (Fin n))‖⁻¹ *
        ‖g x - g (x₀ : EuclideanSpace ℝ (Fin n)) -
          (LinearMap.toContinuousLinearMap L) (x - (x₀ : EuclideanSpace ℝ (Fin n)))‖
  let ψ : E → ℝ := E.restrict θ
  have hψ_eq_target :
      ψ = (fun x : E =>
        ‖g x - (g x₀ + L ((x : EuclideanSpace ℝ (Fin n)) -
          (x₀ : EuclideanSpace ℝ (Fin n))))‖ /
            ‖(x : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖) := by
    funext x
    simp [ψ, θ, div_eq_inv_mul, sub_eq_add_neg, add_assoc, add_comm]
  constructor
  · intro hL
    refine ⟨hL.1, ?_⟩
    have hPunct : Filter.Tendsto ψ (nhdsWithin x₀ {x : E | x ≠ x₀})
        (nhds (0 : ℝ)) := by
      rw [hψ_eq_target]
      exact hL.2
    have hψx₀ : ψ x₀ = 0 := by simp [ψ, θ]
    have hPure : Filter.Tendsto ψ (pure x₀) (nhds (0 : ℝ)) := by
      simpa [hψx₀] using (tendsto_pure_nhds ψ x₀)
    have hSetNe : ({x : E | x ≠ x₀} : Set E) = ({x₀}ᶜ : Set E) := by
      ext x
      simp
    have hPunctCompl : Filter.Tendsto ψ (nhdsWithin x₀ ({x₀}ᶜ : Set E))
        (nhds (0 : ℝ)) := by
      simpa [hSetNe] using hPunct
    have hSubtype : Filter.Tendsto ψ (nhds x₀) (nhds (0 : ℝ)) := by
      have hSup := hPure.sup hPunctCompl
      simpa [pure_sup_nhdsNE] using hSup
    have hAmbient : Filter.Tendsto θ
        (nhdsWithin (x₀ : EuclideanSpace ℝ (Fin n)) E) (nhds (0 : ℝ)) :=
      (tendsto_nhdsWithin_iff_subtype (s := E) (h := x₀.property)
        θ (nhds (0 : ℝ))).2 hSubtype
    rw [hasFDerivWithinAt_iff_tendsto]
    simpa [θ] using hAmbient
  · rintro ⟨hlimit, hDeriv⟩
    refine ⟨hlimit, ?_⟩
    have hAmbient : Filter.Tendsto θ
        (nhdsWithin (x₀ : EuclideanSpace ℝ (Fin n)) E) (nhds (0 : ℝ)) := by
      simpa [θ] using (hasFDerivWithinAt_iff_tendsto.mp hDeriv)
    have hSubtype : Filter.Tendsto ψ (nhds x₀) (nhds (0 : ℝ)) :=
      (tendsto_nhdsWithin_iff_subtype (s := E) (h := x₀.property)
        θ (nhds (0 : ℝ))).1 hAmbient
    have hPunct := hSubtype.mono_left
      (nhdsWithin_le_nhds (s := {x : E | x ≠ x₀}))
    rw [hψ_eq_target] at hPunct
    exact hPunct

/-- Two algebraic linear maps satisfying the subtype derivative condition at an
interior point of a Euclidean domain are equal. -/
theorem derivativeInSeveralVariables_unique
    (n m : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : E → EuclideanSpace ℝ (Fin m))
    (x₀ : E)
    (hinterior : (x₀ : EuclideanSpace ℝ (Fin n)) ∈ interior E)
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hL₁ : HasDerivativeInSeveralVariablesAt n m E f x₀ L₁)
    (hL₂ : HasDerivativeInSeveralVariablesAt n m E f x₀ L₂) :
    L₁ = L₂ := by
  classical
  let fExt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun x => if hx : x ∈ E then f ⟨x, hx⟩ else f x₀
  have hfExt : (fun x : E => fExt x) = f := by
    funext x
    simp [fExt]
  have hFDeriv₁ :
      HasFDerivWithinAt
        fExt
        (LinearMap.toContinuousLinearMap L₁)
        E
        (x₀ : EuclideanSpace ℝ (Fin n)) :=
    ((hasDerivativeInSeveralVariablesAt_iff_hasFDerivWithinAt n m E fExt x₀ L₁).mp
      (by simpa only [hfExt] using hL₁)).2
  have hFDeriv₂ :
      HasFDerivWithinAt
        fExt
        (LinearMap.toContinuousLinearMap L₂)
        E
        (x₀ : EuclideanSpace ℝ (Fin n)) :=
    ((hasDerivativeInSeveralVariablesAt_iff_hasFDerivWithinAt n m E fExt x₀ L₂).mp
      (by simpa only [hfExt] using hL₂)).2
  have hUniqueDiff :
      UniqueDiffWithinAt
        ℝ
        E
        (x₀ : EuclideanSpace ℝ (Fin n)) :=
    uniqueDiffWithinAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp hinterior)
  have hEqCLM :
      LinearMap.toContinuousLinearMap L₁ =
        LinearMap.toContinuousLinearMap L₂ :=
    hUniqueDiff.eq hFDeriv₁ hFDeriv₂
  ext v i
  exact congrArg
    (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) => (T v) i)
    hEqCLM
