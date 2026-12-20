/-
Source: https://github.com/openai/math
-/

/-
Adapted from TailEvaluation and PeriodicEvaluation in openai/math,
adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Tactic

/-! # Joint evaluation of finite jets along a smooth curve -/

@[expose] public noncomputable section

open Function Filter
open scoped ContDiff

namespace ReasLib

/-- If evaluation on jets of order zero is jointly continuous, and coordinate derivatives
are represented by continuous linear maps lowering the jet order, evaluation of a smooth
curve of order-`a` jets is jointly `C^a` in time and space. -/
theorem contDiff_jetEvaluation {n : ℕ} {E : ℕ → Type*}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)]
    (ev : ∀ a, (Fin n → ℝ) → E a →L[ℝ] ℝ)
    (restrict : ∀ a, E (a+1) →L[ℝ] E a)
    (partialDeriv : ∀ a, Fin n → E (a+1) →L[ℝ] E a)
    (hzero : ∀ {J : ℝ → E 0}, Continuous J →
      Continuous (fun p : ℝ × (Fin n → ℝ) => ev 0 p.2 (J p.1)))
    (hrestrict : ∀ a x u, ev a x (restrict a u) = ev (a+1) x u)
    (hspace : ∀ a u x, HasFDerivAt (fun y => ev (a+1) y u)
      (∑ i, ev a x (partialDeriv a i u) • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x)
    (a : ℕ) {J : ℝ → E a} (hJ : ContDiff ℝ a J) :
    ContDiff ℝ a (fun p : ℝ × (Fin n → ℝ) => ev a p.2 (J p.1)) := by
  induction a with
  | zero => exact contDiff_zero.mpr (hzero hJ.continuous)
  | succ a ih =>
    have ht : ContDiff ℝ a (fun p : ℝ × (Fin n → ℝ) => ev (a+1) p.2 (deriv J p.1)) := by
      simpa only [Function.comp_apply, hrestrict] using ih ((restrict a).contDiff.comp hJ.deriv')
    have hJ' : ContDiff ℝ a J := hJ.of_le (by exact_mod_cast Nat.le_succ a)
    let dT (t : ℝ) (x : Fin n → ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight (ev (a+1) x (deriv J t))
    let dX (t : ℝ) (x : Fin n → ℝ) := ∑ i, ev a x (partialDeriv a i (J t)) •
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
    have hT : ContDiff ℝ a (uncurry dT) := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff.comp ht
    have hX : ContDiff ℝ a (uncurry dX) := by
      apply ContDiff.sum
      intro i _
      exact (ih ((partialDeriv a i).contDiff.comp hJ')).smul contDiff_const
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun p => (dT p.1 p.2).coprod (dX p.1 p.2), ?_, ?_⟩
    · apply contDiff_clm_apply_iff.mpr
      intro v
      exact (hT.clm_apply contDiff_const).add
        (hX.clm_apply contDiff_const)
    · intro p
      apply HasStrictFDerivAt.hasFDerivAt
      apply hasStrictFDerivAt_uncurry_coprod (f := fun t x => ev (a+1) x (J t)) (f₁ := dT) (f₂ := dX)
      · apply Eventually.of_forall
        intro r
        exact ((ev (a+1) r.2).hasFDerivAt.comp_hasDerivAt r.1
          ((hJ.differentiable (by simp) r.1).hasDerivAt)).hasFDerivAt
      · exact Eventually.of_forall (fun r => hspace a (J r.1) r.2)
      · exact hT.continuous.continuousAt
      · exact hX.continuous.continuousAt

end ReasLib
