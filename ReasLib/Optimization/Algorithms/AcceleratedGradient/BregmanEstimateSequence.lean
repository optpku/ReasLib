/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Bregman
public import ReasLib.Optimization.Algorithms.AcceleratedGradient.ProxEstimateSequence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import ReasLib.Analysis.Convex.FirstOrder
import ReasLib.LinearAlgebra.AffineMap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bregman estimate sequences for accelerated minimization

The one-step invariant bounds the objective value times the cumulative
weight by the infimum of a regularized sum of first-order models. The
proof propagates the bound using a scaled Bregman proximal minimization,
a lower bound on the old model, and an upper bound on the next objective
value.

The modified run uses weights `(i + 1) / 2` in the model and interpolation
coefficient `2 / (k + 3)` for both the trial point and the new iterate.

## References

* Yurii Nesterov, *Smooth Minimization of Non-Smooth Functions*, Section 5.
-/

public section

open scoped BigOperators

namespace ReasLib.Optimization

/-- The bound on the objective value weighted by the prefix sum propagates to the next
regularized model infimum. The step uses the Bregman prox point with the new weight scaled by
`σ / L`, the extrapolation with the new weight divided by the updated prefix sum, and the
supplied lower-model, scaled prox minimum, and objective upper-bound certificates. -/
theorem estimateInvariant_succ_bregman {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {f d : E → ℝ} {L σ : ℝ} (α : ℕ → ℝ)
    (hQ_convex : Convex ℝ Q) (hf_convex : ConvexOn ℝ Q f)
    (hf_diff : ∀ x ∈ Q, DifferentiableAt ℝ f x)
    (hd_diff : ∀ x ∈ Q, DifferentiableAt ℝ d x)
    (hconv : StrongConvexOn Q σ d) (hσ : 0 < σ) (hL : 0 < L)
    (xSeq ySeq : ℕ → Q) (k : ℕ) (hα_pos : ∀ k, 0 < α k)
    (hα_sq : ∀ k, (α (k + 1)) ^ 2 ≤ (∑ i ∈ Finset.range (k + 2), α i))
    (hRk : (∑ i ∈ Finset.range (k + 1), α i) * f (ySeq k) ≤
      sInf (proxEstimateObjective Q f d L σ α xSeq k '' Q))
    (hzk_bregman :
      ∀ x ∈ Q,
        (L / σ) * bregmanDivergence d (proxEstimateMinimizer Q f d L σ α xSeq k : E) x +
            sInf (proxEstimateObjective Q f d L σ α xSeq k '' Q) ≤
          proxEstimateObjective Q f d L σ α xSeq k x)
    (hVQ_min :
      IsMinOn
        (fun x : E =>
          (L / σ) * bregmanDivergence d (proxEstimateMinimizer Q f d L σ α xSeq k : E) x +
            α (k + 1) *
              (fderiv ℝ f (xSeq (k + 1)))
                (x - (proxEstimateMinimizer Q f d L σ α xSeq k : E)))
        Q
        (_root_.Optimization.bregmanProx Q d (proxEstimateMinimizer Q f d L σ α xSeq k)
          (((σ / L) * α (k + 1)) • fderiv ℝ f (xSeq (k + 1))) : E))
    (hfy_bound :
      let xk1 : E := xSeq (k + 1)
      let g : Module.Dual ℝ E := (fderiv ℝ f (xSeq (k + 1))).toLinearMap
      let γk : ℝ := (σ / L) * α (k + 1)
      let xhat : E :=
        _root_.Optimization.bregmanProx Q d
          (proxEstimateMinimizer Q f d L σ α xSeq k)
          (γk • fderiv ℝ f (xSeq (k + 1)))
      (∑ i ∈ Finset.range (k + 2), α i) * f (ySeq (k + 1)) ≤
        (∑ i ∈ Finset.range (k + 2), α i) * f xk1 +
          α (k + 1) * g (xhat - (proxEstimateMinimizer Q f d L σ α xSeq k : E)))
    (hx_update :
      (xSeq (k + 1) : E) =
        (α (k + 1) / (∑ i ∈ Finset.range (k + 2), α i)) • (proxEstimateMinimizer Q f d L σ α xSeq k : E) +
          (1 - α (k + 1) / (∑ i ∈ Finset.range (k + 2), α i)) • (ySeq k : E)) :
    (∑ i ∈ Finset.range (k + 2), α i) * f (ySeq (k + 1)) ≤
      sInf (proxEstimateObjective Q f d L σ α xSeq (k + 1) '' Q) := by
  classical
  let A : ℝ := (∑ i ∈ Finset.range (k + 2), α i)
  have hA_pos : 0 < A :=
    Finset.sum_pos (fun i _ => hα_pos i) ⟨0, by simp⟩
  have hA_ne : (A : ℝ) ≠ 0 := ne_of_gt hA_pos
  let xk1 : E := xSeq (k + 1)
  let zPoint := proxEstimateMinimizer Q f d L σ α xSeq k
  let zk : E := zPoint
  let ψ := sInf (proxEstimateObjective Q f d L σ α xSeq k '' Q)
  let g : Module.Dual ℝ E := (fderiv ℝ f (xSeq (k + 1))).toLinearMap
  let γk : ℝ := (σ / L) * α (k + 1)
  let xhat : E :=
    _root_.Optimization.bregmanProx Q d zPoint (γk • fderiv ℝ f (xSeq (k + 1)))
  have hpsi_linear :
      (∑ i ∈ Finset.range (k + 1), α i) * (f xk1 + g ((ySeq k : E) - xk1)) ≤
        ψ := by
    have hsupport := hf_convex.firstOrder_of_hasFDerivAt
      (hf_diff _ (xSeq (k + 1)).property).hasFDerivAt
      (xSeq (k + 1)).property (ySeq k).property
    have hweight : 0 ≤ (∑ i ∈ Finset.range (k + 1), α i) :=
      Finset.sum_nonneg (fun i _ => (hα_pos i).le)
    exact (mul_le_mul_of_nonneg_left hsupport hweight).trans hRk
  have hpoint :
      ∀ z ∈ Q,
        A * f (ySeq (k + 1)) ≤
          (L / σ) * d z +
            Finset.sum (Finset.range (k + 2)) (fun i =>
              α i * (f (xSeq i) +
                (fderiv ℝ f (xSeq i)) (z - xSeq i))) := by
    intro z hz
    have hfy :
        A * f (ySeq (k + 1)) ≤ A * f xk1 + α (k + 1) * g (xhat - zk) :=
      hfy_bound
    have hbreg_nonneg : 0 ≤ bregmanDivergence d zk xhat := by
      have hxhatmem : xhat ∈ Q :=
        (_root_.Optimization.bregmanProx Q d zPoint
          (γk • fderiv ℝ f (xSeq (k + 1)))).property
      have hlower := bregmanDivergence_lower_bound hd_diff hconv zk zPoint.property xhat hxhatmem
      have hnonneg :
          0 ≤ (1 / 2 : ℝ) * σ * ‖xhat - zk‖ ^ (2 : ℕ) := by
        have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) := by norm_num
        have hσ_nonneg : 0 ≤ σ := le_of_lt hσ
        have hnorm_nonneg : 0 ≤ ‖xhat - zk‖ ^ (2 : ℕ) := by
          simp
        exact mul_nonneg (mul_nonneg hhalf_nonneg hσ_nonneg) hnorm_nonneg
      exact le_trans hnonneg hlower
    have hLσ_nonneg : 0 ≤ L / σ := by
      exact div_nonneg (le_of_lt hL) (le_of_lt hσ)
    have hB_nonneg : 0 ≤ (L / σ) * bregmanDivergence d zk xhat := by
      exact mul_nonneg hLσ_nonneg hbreg_nonneg
    have hadd :
        A * f xk1 + α (k + 1) * g (xhat - zk) ≤
          (L / σ) * bregmanDivergence d zk xhat +
            A * f xk1 + α (k + 1) * g (xhat - zk) := by
      linarith [hB_nonneg]
    have hVQ_min' :
        (L / σ) * bregmanDivergence d zk xhat +
            α (k + 1) * g (xhat - zk) ≤
          (L / σ) * bregmanDivergence d zk z +
            α (k + 1) * g (z - zk) := by
      exact isMinOn_iff.mp hVQ_min z hz
    have hVQ_min'' :
        (L / σ) * bregmanDivergence d zk xhat +
              A * f xk1 + α (k + 1) * g (xhat - zk) ≤
            (L / σ) * bregmanDivergence d zk z +
              A * f xk1 + α (k + 1) * g (z - zk) := by
      have h := add_le_add_left hVQ_min' (A * f xk1)
      simpa [add_comm, add_left_comm, add_assoc] using h
    have hA_sum : A = (∑ i ∈ Finset.range (k + 1), α i) + α (k + 1) := by
      exact Finset.sum_range_succ α (k + 1)
    have hcombine :
        (∑ i ∈ Finset.range (k + 1), α i) * g ((ySeq k : E) - xk1) +
            α (k + 1) * g (z - xk1) =
          α (k + 1) * g (z - zk) := by
      have hab : (∑ i ∈ Finset.range (k + 1), α i) + α (k + 1) ≠ 0 := hA_sum ▸ hA_ne
      have hm : xk1 = AffineMap.lineMap (ySeq k : E) zk
          (α (k + 1) / ((∑ i ∈ Finset.range (k + 1), α i) + α (k + 1))) := by
        rw [AffineMap.lineMap_apply_module, ← hA_sum]
        exact hx_update.trans (add_comm _ _)
      simpa only [← hm] using
        g.weighted_sub_apply_lineMap ((∑ i ∈ Finset.range (k + 1), α i)) (α (k + 1)) hab z (ySeq k : E) zk
    have hpsi_plus :
        (∑ i ∈ Finset.range (k + 1), α i) * (f xk1 + g ((ySeq k : E) - xk1)) +
            α (k + 1) * (f xk1 + g (z - xk1)) ≤
          ψ +
            α (k + 1) * (f xk1 + g (z - xk1)) := by
      have h :=
        add_le_add_right hpsi_linear
          (α (k + 1) * (f xk1 + g (z - xk1)))
      simpa [add_comm, add_left_comm, add_assoc] using h
    have hpsi_plus' :
        A * f xk1 + α (k + 1) * g (z - zk) ≤
          ψ +
            α (k + 1) * (f xk1 + g (z - xk1)) := by
      calc
        A * f xk1 + α (k + 1) * g (z - zk) =
            ((∑ i ∈ Finset.range (k + 1), α i) + α (k + 1)) * f xk1 + α (k + 1) * g (z - zk) := by
          simp [hA_sum]
        _ =
            (∑ i ∈ Finset.range (k + 1), α i) * f xk1 + α (k + 1) * f xk1 + α (k + 1) * g (z - zk) := by
          ring
        _ =
            (∑ i ∈ Finset.range (k + 1), α i) * f xk1 + α (k + 1) * f xk1 +
              ((∑ i ∈ Finset.range (k + 1), α i) * g ((ySeq k : E) - xk1) +
                α (k + 1) * g (z - xk1)) := by
          rw [← hcombine]
        _ =
            (∑ i ∈ Finset.range (k + 1), α i) * (f xk1 + g ((ySeq k : E) - xk1)) +
              α (k + 1) * (f xk1 + g (z - xk1)) := by
          ring
        _ ≤
            ψ +
              α (k + 1) * (f xk1 + g (z - xk1)) := hpsi_plus
    have hpsi_plus'' :
        (L / σ) * bregmanDivergence d zk z +
              A * f xk1 + α (k + 1) * g (z - zk) ≤
            (L / σ) * bregmanDivergence d zk z +
              ψ +
                α (k + 1) * (f xk1 + g (z - xk1)) := by
      have h := add_le_add_left hpsi_plus' ((L / σ) * bregmanDivergence d zk z)
      simpa [add_comm, add_left_comm, add_assoc] using h
    let term : ℕ → ℝ := fun i =>
      α i * (f (xSeq i) +
        (fderiv ℝ f (xSeq i)) (z - xSeq i))
    have hFk1_lower :
        (L / σ) * bregmanDivergence d zk z +
              ψ +
                α (k + 1) * (f xk1 + g (z - xk1)) ≤
            (L / σ) * d z +
              Finset.sum (Finset.range (k + 2)) term := by
      have h := hzk_bregman z hz
      have hterm :
          term (k + 1) = α (k + 1) * (f xk1 + g (z - xk1)) := by
        simp [term, xk1, g]
      have h'' :
          (L / σ) * bregmanDivergence d zk z +
                ψ +
                  α (k + 1) * (f xk1 + g (z - xk1)) ≤
              (L / σ) * d z + Finset.sum (Finset.range (k + 1)) term + term (k + 1) := by
        rw [hterm]
        exact add_le_add h (le_refl _)
      simpa [term, Finset.sum_range_succ, add_assoc] using h''
    have hfinal :
        A * f (ySeq (k + 1)) ≤
          (L / σ) * d z + Finset.sum (Finset.range (k + 2)) term := by
      exact
        le_trans hfy
          (le_trans hadd (le_trans hVQ_min'' (le_trans hpsi_plus'' hFk1_lower)))
    simpa [term] using hfinal
  apply le_csInf
  · exact ⟨_, ⟨(xSeq (k + 1) : E), (xSeq (k + 1)).property, rfl⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hpoint z hz

/-- A run of the modified accelerated Bregman scheme starts at `ySeq 0 = zSeq 0`.
Each `zSeq k` selects a feasible minimizer of the prefix model with weights `(i + 1) / 2` and
regularizer `(L / σ) * d` if the minimum is attained. The next `xSeq` interpolates from
`ySeq k` toward `zSeq k`
with weight `2 / (k + 3)`. The prox update uses this weight times `σ / L` to scale the
derivative at the new point. The prox point minimizes the resulting tilted Bregman divergence
when its minimum is attained on `Q`. The next `ySeq` interpolates toward that point with the
same weight. If the prefix model has no feasible minimizer, its selector returns
`xSeq k`. If the prox objective has no feasible minimizer, the prox update returns
its base point `zSeq k`. -/
@[expose] def IsModifiedBregmanRun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Set E) (f d : E → ℝ) (L σ : ℝ)
    (xSeq ySeq zSeq xhatSeq : ℕ → Q) : Prop :=
  ySeq 0 = zSeq 0 ∧
  (∀ k, zSeq k = proxEstimateMinimizer Q f d L σ (fun i => ((i : ℝ) + 1) / 2) xSeq k) ∧
  (∀ k, (xSeq (k + 1) : E) =
    (2 / ((k : ℝ) + 3)) • (zSeq k : E) +
      (1 - 2 / ((k : ℝ) + 3)) • (ySeq k : E)) ∧
  (∀ k, xhatSeq (k + 1) =
    _root_.Optimization.bregmanProx Q d (zSeq k)
      (((σ / L) * (2 / ((k : ℝ) + 3))) • fderiv ℝ f (xSeq (k + 1)))) ∧
  (∀ k, (ySeq (k + 1) : E) =
    (2 / ((k : ℝ) + 3)) • (xhatSeq (k + 1) : E) +
      (1 - 2 / ((k : ℝ) + 3)) • (ySeq k : E))

end ReasLib.Optimization
