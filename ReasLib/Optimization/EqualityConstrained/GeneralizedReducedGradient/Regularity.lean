/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.EqualityConstrained.GeneralizedReducedGradient.Run
public import ReasLib.Analysis.Matrix.OperatorNorm
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Regularity of the reduced gradient along bounded runs

At active stages the basic block is invertible. Uniform boundedness of
these inverses allows comparison at two iterates without assuming that
the block is invertible throughout the intervening segment.
-/

public section

noncomputable section
open scoped Matrix.Norms.Frobenius
open ContinuousLinearMap

namespace GeneralizedReducedGradientRun

variable {a b : ℕ}
local notation "B" => EuclideanSpace ℝ (Fin a)
local notation "N" => EuclideanSpace ℝ (Fin b)
local notation "P" => (B × N)

private theorem first_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → F} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun x : P => fderiv ℝ (fun y => f (y, x.2)) x.1) := by
  have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have he : (fun x : P => fderiv ℝ (fun y => f (y, x.2)) x.1) =
      fun x => (fderiv ℝ f x).comp (inl ℝ B N) := by
    funext x
    have ht : HasFDerivAt (fun y : B => (y, x.2)) (inl ℝ B N) x.1 :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    exact (((hf.differentiable (by norm_num) x).hasFDerivAt).comp x.1 ht).fderiv
  rw [he]
  exact h.clm_comp contDiff_const

private theorem second_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → F} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun x : P => fderiv ℝ (fun y => f (x.1, y)) x.2) := by
  have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have he : (fun x : P => fderiv ℝ (fun y => f (x.1, y)) x.2) =
      fun x => (fderiv ℝ f x).comp (inr ℝ B N) := by
    funext x
    have ht : HasFDerivAt (fun y : N => (x.1, y)) (inr ℝ B N) x.2 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact (((hf.differentiable (by norm_num) x).hasFDerivAt).comp x.2 ht).fderiv
  rw [he]
  exact h.clm_comp contDiff_const

private def transposeMatrix (n m : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) →ₗ[ℝ]
    Matrix (Fin n) (Fin m) ℝ where
  toFun D := (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis D.toLinearMap).transpose
  map_add' D E := by simp
  map_smul' r D := by simp

theorem contDiff_partialGradientB {f : P → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun x : P => partialGradientB (fun u v => f (u, v)) x.1 x.2) :=
  (InnerProductSpace.toDual ℝ B).symm.contDiff.comp (first_slice hf)

theorem contDiff_partialGradientN {f : P → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun x : P => partialGradientN (fun u v => f (u, v)) x.1 x.2) :=
  (InnerProductSpace.toDual ℝ N).symm.contDiff.comp (second_slice hf)

theorem contDiff_basicBlock {c : P → B} (hc : ContDiff ℝ 2 c) :
    ContDiff ℝ 1 (fun x : P =>
      (constraintJacobianB (fun u v => c (u, v)) x.1 x.2).transpose) :=
  (transposeMatrix a a).toContinuousLinearMap.contDiff.comp (first_slice hc)

theorem contDiff_nonbasicBlock {c : P → B} (hc : ContDiff ℝ 2 c) :
    ContDiff ℝ 1 (fun x : P =>
      (constraintJacobianN (fun u v => c (u, v)) x.1 x.2).transpose) :=
  (transposeMatrix b a).toContinuousLinearMap.contDiff.comp (second_slice hc)

private theorem bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : ℕ → P} (hb : Bornology.IsBounded (Set.range x))
    {f : P → F} (hf : ContDiff ℝ 1 f) :
    ∃ M > 0, (∀ k, ‖f (x k)‖ ≤ M) ∧ ∀ k l, ‖f (x k) - f (x l)‖ ≤ M * ‖x k - x l‖ := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hkc := isCompact_closedBall (0 : P) R
  obtain ⟨D, hD⟩ := hkc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) hkc
  refine ⟨max 1 (max D (L : ℝ)), lt_of_lt_of_le one_pos (le_max_left _ _), ?_, ?_⟩
  · exact fun k => (hD _ (hR ⟨k, rfl⟩)).trans (le_max_of_le_right (le_max_left _ _))
  · intro k l
    exact (lipschitzOnWith_iff_norm_sub_le.mp hL (hR ⟨k, rfl⟩) (hR ⟨l, rfl⟩)).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (norm_nonneg _))

private lemma action (A : Matrix (Fin a) (Fin b) ℝ) (x : N) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ :=
  (A.toEuclideanLin.toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (Matrix.toEuclideanLin_opNorm_le_frobenius_norm A)
      (norm_nonneg _))

private lemma solve (A : Matrix (Fin a) (Fin a) ℝ) (ha : IsUnit A.det)
    {C : ℝ} (hC : ‖A⁻¹‖ ≤ C) (x : B) :
    ‖x‖ ≤ C * ‖A.toEuclideanLin x‖ := by
  have he : (A⁻¹).toEuclideanLin (A.toEuclideanLin x) = x := by
    ext i
    simp [Matrix.ofLp_toLpLin (2 : ENNReal) (2 : ENNReal), Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ha]
  exact (congrArg norm he).symm.le.trans ((action _ _).trans
    (mul_le_mul_of_nonneg_right hC (norm_nonneg _)))

/-- On an infinite run with bounded iterates and bounded basic inverses,
the multipliers and reduced gradients are bounded and the reduced gradients
vary Lipschitz continuously between any two recorded points. -/
theorem bounded_and_lipschitz_reducedGradient
    (A : @_root_.GeneralizedReducedGradientRun a b)
    (hf : ContDiff ℝ 2 A.objective) (hc : ContDiff ℝ 2 A.constraint)
    (hb : Bornology.IsBounded (Set.range A.iterate))
    (hinv : A.uniformlyBoundedBasicJacobianInverse)
    (ha : ∀ k, 1 ≤ k → A.active k) :
    ∃ M > 0, ∃ G > 0, ∃ L > 0,
      (∀ k, 1 ≤ k → ‖A.multiplier k‖ ≤ M) ∧
      (∀ k, 1 ≤ k → ‖A.reducedGradient k‖ ≤ G) ∧
      ∀ k l, 1 ≤ k → 1 ≤ l →
        ‖A.reducedGradient k - A.reducedGradient l‖ ≤ L * ‖A.iterate k - A.iterate l‖ := by
  let p (x : P) := partialGradientB (fun u v => A.objective (u, v)) x.1 x.2
  let q (x : P) := partialGradientN (fun u v => A.objective (u, v)) x.1 x.2
  let D (x : P) := (constraintJacobianB (fun u v => A.constraint (u, v)) x.1 x.2).transpose
  let E (x : P) := (constraintJacobianN (fun u v => A.constraint (u, v)) x.1 x.2).transpose
  obtain ⟨B₁, hB₁, hp, hp'⟩ := bounds (f := p) hb (contDiff_partialGradientB hf)
  obtain ⟨B₂, hB₂, hq, hq'⟩ := bounds (f := q) hb (contDiff_partialGradientN hf)
  obtain ⟨B₃, hB₃, _, hd'⟩ := bounds (f := D) hb (contDiff_basicBlock hc)
  obtain ⟨B₄, hB₄, he, he'⟩ := bounds (f := E) hb (contDiff_nonbasicBlock hc)
  obtain ⟨C, hc0, hC⟩ := hinv
  change 0 ≤ C at hc0
  have hsolve (k) (hk : 1 ≤ k) (x : B) :
      ‖x‖ ≤ C * ‖(D (A.iterate k)).toEuclideanLin x‖ := by
    have h : A.basicJacobian k = D (A.iterate k) :=
      (A.stepTwoSpec k hk (ha k hk)).basicJacobian_eq
    rw [← h]
    exact solve _ (A.basicJacobian_nonsingular k hk (ha k hk)) (hC k hk (ha k hk)) x
  have hmul (k) (hk : 1 ≤ k) :
      (D (A.iterate k)).toEuclideanLin (A.multiplier k) = p (A.iterate k) := by
    have t := A.stepTwoSpec k hk (ha k hk)
    have h := t.multiplier_eq.symm
    rw [t.basicJacobian_eq] at h
    exact h
  have hred (k) (hk : 1 ≤ k) :
      A.reducedGradient k = q (A.iterate k) -
        (E (A.iterate k)).toEuclideanLin (A.multiplier k) := by
    have t := A.stepTwoSpec k hk (ha k hk)
    have h := t.reducedGradient_eq
    rw [t.nonbasicJacobian_eq] at h
    exact h
  let M := C * B₁ + 1
  let T := C * (B₁ + B₃ * M)
  have hm : 0 < M := by unfold M; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  have hlam (k) (hk : 1 ≤ k) : ‖A.multiplier k‖ ≤ M := by
    have h := hsolve k hk (A.multiplier k)
    rw [hmul k hk] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hp k) hc0).trans (lt_add_one _).le)
  refine ⟨M, hm, B₂ + B₄ * M, by positivity, B₂ + B₄ * T + B₄ * M, by positivity,
    hlam, ?_, ?_⟩
  · intro k hk
    rw [hred k hk]
    exact (norm_sub_le _ _).trans (add_le_add (hq k) ((action _ _).trans
      (mul_le_mul (he k) (hlam k hk) (norm_nonneg _) hB₄.le)))
  intro k l hk hl
  let r := ‖A.iterate k - A.iterate l‖
  have hr : 0 ≤ r := norm_nonneg _
  have hdlam : ‖A.multiplier k - A.multiplier l‖ ≤ T * r := by
    have hid : (D (A.iterate k)).toEuclideanLin (A.multiplier k - A.multiplier l) =
        p (A.iterate k) - p (A.iterate l) -
          (D (A.iterate k) - D (A.iterate l)).toEuclideanLin (A.multiplier l) := by
      rw [map_sub, map_sub, LinearMap.sub_apply, hmul k hk, hmul l hl]
      abel
    apply (hsolve k hk _).trans
    rw [hid, show T * r = C * (B₁ * r + (B₃ * r) * M) by unfold T; ring]
    apply mul_le_mul_of_nonneg_left _ hc0
    exact (norm_sub_le _ _).trans (add_le_add (hp' k l) ((action _ _).trans
      (mul_le_mul (hd' k l) (hlam l hl) (norm_nonneg _) (mul_nonneg hB₃.le hr))))
  have hid : A.reducedGradient k - A.reducedGradient l =
      q (A.iterate k) - q (A.iterate l) -
        (E (A.iterate k)).toEuclideanLin (A.multiplier k - A.multiplier l) -
        (E (A.iterate k) - E (A.iterate l)).toEuclideanLin (A.multiplier l) := by
    rw [hred k hk, hred l hl, map_sub, map_sub, LinearMap.sub_apply]
    abel
  rw [hid]
  change _ ≤ (B₂ + B₄ * T + B₄ * M) * r
  calc
    _ ≤ B₂ * r + B₄ * (T * r) + B₄ * r * M :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (hq' k l) ((action _ _).trans
          (mul_le_mul (he k) hdlam (norm_nonneg _) hB₄.le))))
        ((action _ _).trans (mul_le_mul (he' k l) (hlam l hl) (norm_nonneg _)
          (mul_nonneg hB₄.le hr))))
    _ = _ := by ring

end GeneralizedReducedGradientRun
