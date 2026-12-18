/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz
public import ReasLib.Analysis.Calculus.ContDiff.Lipschitz
import Mathlib.Tactic.NormNum

/-!
# The Hessian bound and the second Taylor coefficient on the whole space
-/

@[expose] public section

noncomputable section

namespace HasLipschitzContinuousHessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {L : NNReal}

/-- Currying the two arguments preserves the norm of the difference. -/
theorem two_norm_sub (f : E → ℝ) (x y : E) :
    ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ =
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ := by
  let e := (continuousMultilinearCurryRightEquiv' ℝ 1 E ℝ).trans
    (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ))
  have h (p : E) : e (iteratedFDeriv ℝ 2 f p) = fderiv ℝ (fderiv ℝ f) p := by
    rw [iteratedFDeriv_succ_eq_comp_right]
    ext u v
    simp [e]
  rw [← e.norm_map, map_sub, h, h]

theorem taylor (hf : f ∈ C22[L]) :
    f ∈ taylorCoeffLipschitzClass 2 2 L Set.univ := by
  refine ⟨le_rfl,ftaylorSeries ℝ f,?_,?_⟩
  · rw [hasFTaylorSeriesUpToOn_univ_iff]
    exact hf.contDiff.ftaylorSeries
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x _ y _
  have h (p : E) : ftaylorSeries ℝ f p 2 = iteratedFDeriv ℝ 2 f p :=
    hf.contDiff.ftaylorSeries.eq_iteratedFDeriv le_rfl p
  rw [h,h,two_norm_sub]
  exact sndFDeriv_norm_sub_le hf x y

theorem iff_taylor :
    f ∈ C22[L] ↔ f ∈ taylorCoeffLipschitzClass 2 2 L Set.univ := by
  refine ⟨taylor,fun h => ⟨?_,?_⟩⟩
  · exact contDiffOn_univ.mp (taylorCoeffLipschitzClass.contDiffOn (p:=3) h)
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [← two_norm_sub]
  exact HasIteratedFDerivLipschitzConstantOfDegree.norm_sub_le (p:=3) h x y

/-- A least admissible Hessian bound gives the canonical third degree constant. -/
theorem constant_eq [HasIteratedFDerivLipschitzConstantOfDegree 3 f]
    (hL : IsLeast {c : NNReal | f ∈ C22[c]} L) :
    iteratedFDerivLipschitzConstantOfDegree f 3 = L := by
  unfold iteratedFDerivLipschitzConstantOfDegree
  apply IsLeast.csInf_eq
  exact ⟨taylor hL.1, fun _ hc => hL.2 (iff_taylor.mpr hc)⟩

end HasLipschitzContinuousHessian
