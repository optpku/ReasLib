/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! # The integral Hessian and the quadratic Taylor remainder -/

@[expose] public noncomputable section

open MeasureTheory Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The bilinear coefficient of the exact quadratic remainder about `c`. -/
def integralHessian (g : E → F) (c x : E) : E →L[ℝ] E →L[ℝ] F :=
  ∫ t in (0 : ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ g) (c + t • (x - c))

/-- For a function of class `C^(n+2)`, the integral Hessian is of class `C^n`
jointly in the two endpoints. -/
theorem ContDiff.integralHessian {g : E → F} {m : WithTop ℕ∞} {n : ℕ∞}
    (hg : ContDiff ℝ m g) (h : (n : WithTop ℕ∞) + 1 + 1 ≤ m) :
    ContDiff ℝ n (fun p : E × E => _root_.integralHessian g p.1 p.2) := by
  have h₁ : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (fderiv ℝ g) := hg.fderiv_right h
  have h₂ : ContDiff ℝ n (fderiv ℝ (fderiv ℝ g)) := h₁.fderiv_right le_rfl
  have hp : ContDiff ℝ n (fun p : (E × E) × ℝ => p.1.1 + p.2 • (p.1.2 - p.1.1)) := by fun_prop
  exact intervalIntegral.contDiff ((contDiff_const.sub contDiff_snd).smul (h₂.comp hp)) 0 1

/-- The diagonal gives the usual quadratic Taylor polynomial. -/
theorem integralHessian_diag [CompleteSpace F] (g : E → F) (c : E) :
    integralHessian g c c = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ g) c := by
  have hint : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun t => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)]
    norm_num [intervalIntegral.integral_const, integral_id]
  simp only [integralHessian, sub_self, smul_zero, add_zero]
  rw [intervalIntegral.integral_smul_const (fun t : ℝ => 1 - t) _, hint]

theorem integralHessian_apply (g : E → F) (hg : ContDiff ℝ 2 g) (c x u v : E) :
    integralHessian g c x u v =
      ∫ t in (0 : ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ g) (c + t • (x - c)) u v := by
  have h₁ : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by decide)
  have hB : Continuous (fun t : ℝ => (1 - t) • fderiv ℝ (fderiv ℝ g) (c + t • (x - c))) :=
    (continuous_const.sub continuous_id).smul ((h₁.continuous_fderiv one_ne_zero).comp (by fun_prop))
  rw [integralHessian, ContinuousLinearMap.intervalIntegral_apply (hB.intervalIntegrable 0 1) u,
    ContinuousLinearMap.intervalIntegral_apply ((hB.clm_apply continuous_const).intervalIntegrable 0 1) v]
  rfl

theorem integralHessian_symm (g : E → F) (hg : ContDiff ℝ 2 g) (c x u v : E) :
    integralHessian g c x u v = integralHessian g c x v u := by
  rw [integralHessian_apply g hg, integralHessian_apply g hg]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  rw [hg.contDiffAt.isSymmSndFDerivAt (by norm_num [minSmoothness]) u v]

/-- Taylor's formula on a segment. Differentiate the linear extrapolation to
`x` from a moving base point along the segment. -/
theorem sub_eq_fderiv_add_integralHessian [CompleteSpace F] (g : E → F) (hg : ContDiff ℝ 2 g) (c x : E) :
    g x - g c = fderiv ℝ g c (x - c) + integralHessian g c x (x - c) (x - c) := by
  rw [integralHessian_apply g hg]
  let d := x - c
  let p (t : ℝ) := c + t • d
  let A (t : ℝ) := g (p t) + (1 - t) • fderiv ℝ g (p t) d
  have h₁ : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by decide)
  have hA (t : ℝ) : HasDerivAt A ((1 - t) • fderiv ℝ (fderiv ℝ g) (p t) d d) t := by
    have hp : HasDerivAt p d t := by
      simpa [p] using ((hasDerivAt_id' t).smul_const d).const_add c
    have h := (hg.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t hp
    have h' := ((h₁.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hp).clm_apply
      (hasDerivAt_const t d)
    refine (h.add (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul h')).congr_deriv ?_
    simp [add_comm]
  have hc : Continuous (fun t : ℝ => (1 - t) • fderiv ℝ (fderiv ℝ g) (p t) d d) :=
    (continuous_const.sub continuous_id).smul
      ((((h₁.continuous_fderiv one_ne_zero).comp (by unfold p; fun_prop)).clm_apply
        continuous_const).clm_apply continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hA t) (hc.intervalIntegrable 0 1)]
  simp [A, p, d]
  abel

/-- Evaluation of a segment at fixed time is linear in the pair of endpoints. -/
def ContinuousLinearMap.segmentEval (t : ℝ) : (E × E) →L[ℝ] E :=
  (1 - t) • ContinuousLinearMap.fst ℝ E E + t • ContinuousLinearMap.snd ℝ E E

theorem ContinuousLinearMap.segmentEval_apply (t : ℝ) (p : E × E) :
    segmentEval t p = p.1 + t • (p.2 - p.1) := by
  change (1 - t) • p.1 + t • p.2 = _
  rw [sub_smul, one_smul, smul_sub]
  abel

theorem ContinuousLinearMap.norm_segmentEval_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(segmentEval t : (E × E) →L[ℝ] E)‖ ≤ 1 := by
  unfold segmentEval
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
    Real.norm_of_nonneg ht.1]
  exact (add_le_add
    (mul_le_of_le_one_right (sub_nonneg.mpr ht.2) (ContinuousLinearMap.norm_fst_le ℝ E E))
    (mul_le_of_le_one_right ht.1 (ContinuousLinearMap.norm_snd_le ℝ E E))).trans_eq (sub_add_cancel _ _)

/-- Differentiation of the integral Hessian in both endpoints. -/
theorem hasFDerivAt_integralHessian (g : E → F) (hg : ContDiff ℝ 3 g) (p : E × E) :
    HasFDerivAt (fun q : E × E => integralHessian g q.1 q.2)
      (∫ t in (0 : ℝ)..1, (1 - t) • (fderiv ℝ (fderiv ℝ (fderiv ℝ g))
        (p.1 + t • (p.2 - p.1))).comp (ContinuousLinearMap.segmentEval t)) p := by
  let H := fderiv ℝ (fderiv ℝ g)
  have h₁ : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right (by decide)
  have h₂ : ContDiff ℝ 1 H := h₁.fderiv_right (by decide)
  let A (q : E × E) (t : ℝ) := (1 - t) • H (q.1 + t • (q.2 - q.1))
  have hA : ContDiff ℝ 1 A.uncurry := by unfold A Function.uncurry; fun_prop
  have h := intervalIntegral.hasFDerivAt_of_contDiffOn A univ isOpen_univ
    0 1 univ isOpen_univ (subset_univ _) p (mem_univ p) hA.contDiffOn
  convert h using 1 <;> try rfl
  apply intervalIntegral.integral_congr
  intro t _
  have hd := ((h₂.differentiable one_ne_zero _).hasFDerivAt.comp p
    (ContinuousLinearMap.segmentEval t).hasFDerivAt).const_smul (1 - t)
  simpa only [A, H, Pi.smul_def, Function.comp_def, ContinuousLinearMap.segmentEval_apply] using
    hd.fderiv.symm

/-- The derivative in the second endpoint has the extra weight `t`. -/
theorem hasFDerivAt_integralHessian_right (g : E → F) (hg : ContDiff ℝ 3 g) (c x : E) :
    HasFDerivAt (integralHessian g c)
      (∫ t in (0 : ℝ)..1, (1 - t) • (fderiv ℝ (fderiv ℝ (fderiv ℝ g))
        (c + t • (x - c))).comp (t • ContinuousLinearMap.id ℝ E)) x := by
  have h₁ : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right (by decide)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ g)) := h₁.fderiv_right (by decide)
  let A (v : E) (t : ℝ) := (1 - t) • fderiv ℝ (fderiv ℝ g) (c + t • (v - c))
  have hA : ContDiff ℝ 1 A.uncurry := by unfold A Function.uncurry; fun_prop
  have h := intervalIntegral.hasFDerivAt_of_contDiffOn A univ isOpen_univ
    0 1 univ isOpen_univ (subset_univ _) x (mem_univ x) hA.contDiffOn
  convert h using 1 <;> try rfl
  apply intervalIntegral.integral_congr
  intro t _
  exact (((h₂.differentiable one_ne_zero _).hasFDerivAt.comp x
    ((((hasFDerivAt_id x).sub_const c).const_smul t).const_add c)).const_smul (1 - t)).fderiv.symm

end
