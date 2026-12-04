/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.Likelihood.Poisson.Gradient
public import ReasLib.Optimization.NonnegativeOrthant.CriticalPoint
import ReasLib.Analysis.Calculus.Gradient.LocalExtr
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-order optimality for Poisson likelihood maximizers

A maximizer of the Poisson log-likelihood over nonnegative vectors with
positive predictions and prescribed total prediction mass is a critical
point of the negative log-likelihood on the nonnegative orthant.
The proof rescales single-coordinate perturbations to keep the total mass fixed.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 9.
-/

public section

noncomputable section

open scoped BigOperators Topology

namespace PoissonInverse

/-- A single-coordinate perturbation `f + t eⱼ` of a feasible point remains in the
Poisson log-likelihood constraint set after rescaling by
`(∑ i, d i) / (∑ i, d i + t * RichardsonLucy.columnSum K j)` if the data mass,
denominator, and perturbed forward coordinates are positive and `f j + t ≥ 0`. -/
private theorem scaledSinglePerturb_mem_logLikelihoodConstraintSet
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n))
    (hf_mem : f ∈ logLikelihoodConstraintSet K d)
    (j : Fin n)
    (t : ℝ)
    (hs_pos : 0 < ∑ i : Fin m, d i)
    (hden : 0 < ∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j)
    (hcoord : 0 ≤ f j + t)
    (hforward_t : ∀ i : Fin m, 0 < Matrix.mulVec K (f + t • EuclideanSpace.single j (1 : ℝ)) i) :
    ((∑ i : Fin m, d i) / (∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j)) •
      (f + t • EuclideanSpace.single j (1 : ℝ)) ∈ logLikelihoodConstraintSet K d := by
  obtain ⟨hf_feasible, _, hf_mass⟩ := (mem_logLikelihoodConstraintSet K d f).mp hf_mem
  have hscale_pos :
      0 <
        (∑ i : Fin m, d i) / (∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j) :=
    div_pos hs_pos hden
  have hscale_nonneg :
      0 ≤
        (∑ i : Fin m, d i) / (∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j) :=
    hscale_pos.le
  have hcol (j : Fin n) :
      RichardsonLucy.columnSum K j = ∑ i : Fin m, K i j := by
    simpa [Matrix.mulVec, dotProduct] using
      congrArg (fun g : Fin n → ℝ ↦ g j)
        (RichardsonLucy.columnSum_eq_mulVec_transpose_one K)
  rw [mem_logLikelihoodConstraintSet K d]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_dual_problem_feasible_set] at hf_feasible ⊢
    intro k
    by_cases hk : k = j
    · subst hk
      simpa [EuclideanSpace.single, mul_add] using
        (mul_nonneg hscale_nonneg hcoord)
    · simpa [EuclideanSpace.single, hk, hscale_nonneg] using
        mul_nonneg hscale_nonneg (hf_feasible k)
  · intro i
    have hvec :
        (((∑ i : Fin m, d i) / (∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j)) •
          (f + t • EuclideanSpace.single j (1 : ℝ))).ofLp
          =
        ((∑ i : Fin m, d i) / (∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j)) •
          (f.ofLp + t • (EuclideanSpace.single j (1 : ℝ)).ofLp) := by
      simp [WithLp.ofLp_smul, WithLp.ofLp_add]
    rw [hvec, Matrix.mulVec_smul]
    simpa using mul_pos hscale_pos (hforward_t i)
  · calc
      ∑ i : Fin m,
          Matrix.mulVec K
            (((∑ i : Fin m, d i) / (∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j)) •
              (f + t • EuclideanSpace.single j (1 : ℝ))) i
          =
        ((∑ i : Fin m, d i) / (∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j)) *
          ∑ i : Fin m, Matrix.mulVec K (f + t • EuclideanSpace.single j (1 : ℝ)) i := by
            let scale : ℝ :=
              (∑ i : Fin m, d i) / (∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j)
            calc
              ∑ i : Fin m, Matrix.mulVec K (scale • (f + t • EuclideanSpace.single j (1 : ℝ))) i
                  = ∑ i : Fin m, (scale • Matrix.mulVec K (f + t • EuclideanSpace.single j (1 : ℝ))) i := by
                      rw [Matrix.mulVec_smul]
              _ = scale * ∑ i : Fin m, Matrix.mulVec K (f + t • EuclideanSpace.single j (1 : ℝ)) i := by
                    simp [Finset.mul_sum, Pi.smul_apply]
              _ = ((∑ i : Fin m, d i) / (∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j)) *
                    ∑ i : Fin m, Matrix.mulVec K (f + t • EuclideanSpace.single j (1 : ℝ)) i := by
                      simp [scale]
      _ =
        ((∑ i : Fin m, d i) / (∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j)) *
          (∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j) := by
            congr 1
            calc
              ∑ i : Fin m, Matrix.mulVec K (f + t • EuclideanSpace.single j (1 : ℝ)) i
                  = ∑ i : Fin m, Matrix.mulVec K f i +
                      ∑ i : Fin m, Matrix.mulVec K (t • EuclideanSpace.single j (1 : ℝ)) i := by
                        simp [Matrix.mulVec_add, Pi.add_apply, Finset.sum_add_distrib]
              _ = ∑ i : Fin m, Matrix.mulVec K f i + t * ∑ i : Fin m, K i j := by
                    congr 1
                    calc
                      ∑ i : Fin m, Matrix.mulVec K (t • EuclideanSpace.single j (1 : ℝ)) i
                          = ∑ i : Fin m, t * K i j := by
                              refine Finset.sum_congr rfl fun i _ ↦ ?_
                              have hsingle :
                                  K.mulVec (EuclideanSpace.single j (1 : ℝ)).ofLp i = K i j := by
                                simpa [Matrix.col_apply] using
                                  congrArg (fun v : Fin m → ℝ ↦ v i) (Matrix.mulVec_single_one K j)
                              rw [Matrix.mulVec_smul]
                              simp [Pi.smul_apply, hsingle, mul_comm]
                      _ = t * ∑ i : Fin m, K i j := by
                            rw [Finset.mul_sum]
              _ = ∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j := by
                    rw [hf_mass, ← hcol j]
      _ = ∑ i : Fin m, d i := by
            field_simp [hden.ne']

/-- A maximizer of the Poisson log-likelihood on the nonnegative set with strictly
positive forward coordinates and fixed forward mass equal to the data mass is a
nonnegative-orthant critical point of the Poisson negative log-likelihood, provided
the maximizer belongs to that constraint set. -/
theorem isCriticalPoint_negLogLikelihood_of_isMaxOn_logLikelihood
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n))
    (hf_mem : f ∈ logLikelihoodConstraintSet K d)
    (hmax : IsMaxOn (logLikelihood K d) (logLikelihoodConstraintSet K d) f) :
    NonnegativeOrthant.IsCriticalPoint (negLogLikelihood K d) f := by
  obtain ⟨hf_feasible, hforward, hmass⟩ := (mem_logLikelihoodConstraintSet K d f).mp hf_mem
  have hf_nonneg : ∀ j : Fin n, 0 ≤ f j := by
    simpa [mem_dual_problem_feasible_set] using hf_feasible
  -- On the constraint set the negative log-likelihood is the data mass minus the log-likelihood.
  have hmin :
      IsLocalMinOn (negLogLikelihood K d) (logLikelihoodConstraintSet K d) f := by
    refine (show IsMinOn (negLogLikelihood K d) (logLikelihoodConstraintSet K d) f from ?_).isLocalMinOn
    rw [isMinOn_iff]
    intro x hx
    have hlog :
        ∑ i : Fin m, d i * Real.log (Matrix.mulVec K x i) ≤
          ∑ i : Fin m, d i * Real.log (Matrix.mulVec K f i) := by
      simpa [logLikelihood_def] using (isMaxOn_iff.mp hmax) x hx
    have hxmass := sum_mulVec_eq_sum_data_of_mem_logLikelihoodConstraintSet hx
    have hineq :
        ∑ i : Fin m, Matrix.mulVec K f i -
            ∑ i : Fin m, d i * Real.log (Matrix.mulVec K f i) ≤
          ∑ i : Fin m, Matrix.mulVec K x i -
            ∑ i : Fin m, d i * Real.log (Matrix.mulVec K x i) := by
      nlinarith [hlog, hmass, hxmass]
    simpa [negLogLikelihood_def, Finset.sum_sub_distrib] using hineq
  have hJ_diff : DifferentiableAt ℝ (negLogLikelihood K d) f :=
    (hasFDerivAt_negLogLikelihood K d f hforward).differentiableAt
  have hsum_zero := sum_mul_gradient_negLogLikelihood_eq_zero K d f hf_mem
  have hgrad_nonneg : ∀ j : Fin n, 0 ≤ gradient (negLogLikelihood K d) f j := by
    intro j
    by_cases hm : m = 0
    · -- With no observations the coordinate gradient formula is zero.
      have hgrad_zero : gradient (negLogLikelihood K d) f j = 0 := by
        have hcol_zero : RichardsonLucy.columnSum K j = 0 := by
          subst hm
          simpa [Matrix.mulVec, dotProduct] using
            congrArg (fun g : Fin n → ℝ ↦ g j)
              (RichardsonLucy.columnSum_eq_mulVec_transpose_one K)
        have hsum_zero :
            ∑ i : Fin m, K i j * (d i / Matrix.mulVec K f i) = 0 := by
          subst hm
          simp
        rw [gradient_negLogLikelihood_apply K d f hforward j, hcol_zero, hsum_zero]
        simp
      simp [hgrad_zero]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      let i0 : Fin m := ⟨0, hm_pos⟩
      have hs_pos_forward : 0 < ∑ i : Fin m, Matrix.mulVec K f i := by
        have hle :
            Matrix.mulVec K f i0 ≤ ∑ i : Fin m, Matrix.mulVec K f i := by
          simpa using
            (Finset.single_le_sum
              (fun i _ ↦ (hforward i).le)
              (by simp : i0 ∈ (Finset.univ : Finset (Fin m))))
        nlinarith [hforward i0, hle]
      have hs_pos : 0 < ∑ i : Fin m, d i := by
        simpa [hmass] using hs_pos_forward
      have hforward_eventually :
          ∀ᶠ t in 𝓝[>] (0 : ℝ),
            ∀ i : Fin m, 0 < Matrix.mulVec K (f + t • EuclideanSpace.single j (1 : ℝ)) i := by
        simpa [Filter.Eventually, Set.ofPred_forall] using
          (Filter.iInter_mem.2 fun i : Fin m ↦ by
            have hcont :
                Continuous fun t : ℝ ↦
                  Matrix.mulVec K (f + t • EuclideanSpace.single j (1 : ℝ)) i := by
              continuity
            have hmem :
                Matrix.mulVec K
                    (f + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ))
                    i ∈ Set.Ioi (0 : ℝ) := by
              simpa using hforward i
            exact
              ((hcont.continuousAt.eventually
                (IsOpen.mem_nhds isOpen_Ioi hmem)).filter_mono inf_le_left))
      have hden_eventually :
          ∀ᶠ t in 𝓝[>] (0 : ℝ),
            0 < ∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j := by
        have hcont :
            Continuous fun t : ℝ ↦ ∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j := by
          continuity
        have hmem :
            (∑ i : Fin m, d i + (0 : ℝ) * RichardsonLucy.columnSum K j) ∈ Set.Ioi (0 : ℝ) := by
          simpa using hs_pos
        exact
          ((hcont.continuousAt.eventually
            (IsOpen.mem_nhds isOpen_Ioi hmem)).filter_mono inf_le_left)
      have hpos_eventually : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := by
        exact self_mem_nhdsWithin
      obtain ⟨t, ht_pos, hden_t, hforward_t⟩ :=
        (hpos_eventually.and <| hden_eventually.and hforward_eventually).exists
      have hcoord_t : 0 ≤ f j + t := by
        nlinarith [hf_nonneg j, ht_pos]
      -- Rescale a positive coordinate step to preserve the forward mass.
      let scale : ℝ :=
        (∑ i : Fin m, d i) / (∑ i : Fin m, d i + t * RichardsonLucy.columnSum K j)
      let y : EuclideanSpace ℝ (Fin n) :=
        scale • (f + t • EuclideanSpace.single j (1 : ℝ))
      have hy_mem : y ∈ logLikelihoodConstraintSet K d := by
        simpa [y, scale] using
          scaledSinglePerturb_mem_logLikelihoodConstraintSet
            K d f hf_mem j t hs_pos hden_t hcoord_t hforward_t
      have hscale_pos : 0 < scale := by
        exact div_pos hs_pos hden_t
      have hdisp :
          y - f =
            (scale * t) • EuclideanSpace.single j (1 : ℝ) + (scale - 1) • f := by
        ext k
        by_cases hk : k = j
        · subst hk
          simp [y, scale, EuclideanSpace.single, sub_eq_add_neg]
          ring
        · simp [y, scale, EuclideanSpace.single, hk, sub_eq_add_neg]
          ring
      have hinner_f :
          inner ℝ (gradient (negLogLikelihood K d) f) f = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simpa [dotProduct, mul_comm] using hsum_zero
      have hinner_nonneg :
          0 ≤ inner ℝ (gradient (negLogLikelihood K d) f) (y - f) :=
        IsLocalMinOn.inner_gradient_sub_nonneg
          (negLogLikelihood K d)
          (convex_logLikelihoodConstraintSet K d)
          hf_mem
          hmin
          hJ_diff
          hy_mem
      rw [hdisp, inner_add_right, inner_smul_right, inner_smul_right, hinner_f] at hinner_nonneg
      have hprod_nonneg : 0 ≤ scale * t * gradient (negLogLikelihood K d) f j := by
        simpa [gradient_apply_eq_fderiv_single, EuclideanSpace.inner_single_right,
          mul_comm, mul_left_comm, mul_assoc] using
          hinner_nonneg
      by_contra hgrad_neg
      have hgrad_neg' : gradient (negLogLikelihood K d) f j < 0 := lt_of_not_ge hgrad_neg
      have hscale_t_pos : 0 < scale * t := mul_pos hscale_pos ht_pos
      have hprod_neg : scale * t * gradient (negLogLikelihood K d) f j < 0 := by
        exact mul_neg_of_pos_of_neg hscale_t_pos hgrad_neg'
      linarith
  have hcomp :
      ∀ j : Fin n, f j * gradient (negLogLikelihood K d) f j = 0 := by
    have hterm_nonneg :
        ∀ j : Fin n, 0 ≤ f j * gradient (negLogLikelihood K d) f j := by
      intro j
      exact mul_nonneg (hf_nonneg j) (hgrad_nonneg j)
    have hzero_all :
        ∀ j : Fin n, f j * gradient (negLogLikelihood K d) f j = 0 := by
      simpa using
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ ↦ hterm_nonneg j)).mp hsum_zero
    exact hzero_all
  refine NonnegativeOrthant.ofConditions ?_ hgrad_nonneg hcomp
  simpa [mem_dual_problem_feasible_set] using hf_feasible

end PoissonInverse
