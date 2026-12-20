/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FiniteMax
public import ReasLib.Analysis.Convex.GradientModel

/-!
# Affine models of finite maxima

The model of a finite maximum at a base point takes the maximum of the first-order
Taylor models of its components. It is convex and can be evaluated with an added
quadratic regularization term.

For convex components differentiable at a feasible base point, that point minimizes
the original objective on the convex feasible set exactly when its model is everywhere
at least the objective value at the base point.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapter 2.
-/

public section

open scoped Gradient
open InnerProductSpace

noncomputable section

universe u

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The affine approximation of a finite max-type objective at `xBar` is the pointwise maximum
of its components' first-order Taylor models at `xBar`, formed using their totalized gradients. -/
@[expose] def maxTypeAffineApproximation (fi : ι → E → ℝ) (xBar : E) : E → ℝ :=
  maxTypeObjective (fun i ↦ ReasLib.Analysis.Convex.gradientAffineModel (fi i) xBar)

/-- Evaluating the max-type affine approximation at `x` gives the finite maximum of the
component first-order Taylor models at `xBar` evaluated at `x`. -/
theorem maxTypeAffineApproximation_apply_firstOrderTaylorModelAt
    (fi : ι → E → ℝ) (xBar x : E) :
    maxTypeAffineApproximation fi xBar x =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : ι ↦ ReasLib.Analysis.Convex.gradientAffineModel (fi i) xBar x) :=
  maxTypeObjective_apply (fun i ↦ ReasLib.Analysis.Convex.gradientAffineModel (fi i) xBar) x

/-- Evaluating the max-type affine approximation at `x` takes the finite maximum of the
component values at `xBar` plus their totalized gradient pairings with `x - xBar`. -/
theorem maxTypeAffineApproximation_apply
    (fi : ι → E → ℝ) (xBar x : E) :
    maxTypeAffineApproximation fi xBar x =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : ι ↦ fi i xBar + inner ℝ (∇ (fi i) xBar) (x - xBar)) := by
  simpa only [firstOrderTaylorModelAt_apply] using
    maxTypeAffineApproximation_apply_firstOrderTaylorModelAt fi xBar x

namespace ReasLib.Analysis.Convex

/-- Evaluating the quadratically regularized finite max-affine model at `x` adds
the squared-distance penalty centered at `xBar`, scaled by `γ / 2`, to the maximum
of the component affine values at `x`. -/
theorem maxTypeAffineApproximation_regularized_apply
    (fi : ι → E → ℝ) (γ : ℝ) (xBar x : E) :
    quadraticallyRegularizedObjective (maxTypeAffineApproximation fi xBar) γ xBar x =
      Finset.univ.sup' Finset.univ_nonempty
          (fun i : ι ↦ fi i xBar + inner ℝ (∇ (fi i) xBar) (x - xBar)) +
        (γ / 2) * ‖x - xBar‖ ^ (2 : ℕ) := by
  rw [quadraticallyRegularizedObjective_apply, maxTypeAffineApproximation_apply]

end ReasLib.Analysis.Convex

/-- The max-type affine approximation is convex on every convex set `s` because each of its
component models is affine. -/
theorem maxTypeAffineApproximation_convexOn
    (s : Set E) (hs : Convex ℝ s)
    (fi : ι → E → ℝ) (xBar : E) :
    ConvexOn ℝ s (maxTypeAffineApproximation fi xBar) := by
  refine maxTypeObjective_convexOn s
    (fun i ↦ ReasLib.Analysis.Convex.gradientAffineModel (fi i) xBar) ?_
  intro i
  exact firstOrderTaylorModelAt_convexOn s hs (fi i) xBar

namespace ReasLib.Analysis.Convex

open Filter Asymptotics
open scoped Topology

/-- If a function differentiable at `xStar` has value at most `m` there and its affine
gradient model at `xStar` has value strictly below `m` at `x`, then the function is
strictly below `m` along `xStar + t • (x - xStar)` for sufficiently small positive `t`. -/
private theorem eventually_lt_max_of_affineApproximation_lt
    {f : E → ℝ} {xStar x : E} {m : ℝ}
    (hf : DifferentiableAt ℝ f xStar)
    (hxStar_le : f xStar ≤ m)
    (haff : f xStar + inner ℝ (∇ f xStar) (x - xStar) < m) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f (xStar + t • (x - xStar)) < m := by
  let d : E := x - xStar
  let δ : ℝ := m - (f xStar + inner ℝ (∇ f xStar) d)
  have hδ : 0 < δ := by
    simpa [d, δ] using sub_pos.mpr haff
  let c : ℝ := δ / (2 * (‖d‖ + 1))
  have hc : 0 < c := by
    have hden : 0 < 2 * (‖d‖ + 1) := by
      positivity
    positivity
  let path : ℝ → E := fun t ↦ xStar + t • d
  have hpath : Tendsto path (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds xStar) := by
    have hcont : Continuous path := by
      dsimp [path]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hpath0 : Tendsto path (nhds (0 : ℝ)) (nhds (path 0)) := hcont.continuousAt.tendsto
    simpa [path] using
      (hpath0.mono_left nhdsWithin_le_nhds :
        Tendsto path (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (path 0)))
  have hrem :
      ((fun y : E ↦ f y - f xStar - inner ℝ (∇ f xStar) (y - xStar)) ∘ path)
        =o[nhdsWithin (0 : ℝ) (Set.Ioi 0)] ((fun y : E ↦ y - xStar) ∘ path) := by
    exact
      (hasGradientAt_iff_isLittleO.mp hf.hasGradientAt).comp_tendsto hpath
  have hsmall :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖f (path t) - (f xStar + inner ℝ (∇ f xStar) (path t - xStar))‖ ≤
          c * ‖path t - xStar‖ := by
    simpa [Function.comp, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hrem.bound hc
  have hIoc : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hsmall, hIoc] with t ht_small ht
  have ht_nonneg : 0 ≤ t := le_of_lt ht.1
  have ht_le : t ≤ 1 := ht.2
  have hsub : path t - xStar = t • d := by
    simp [path]
  have hnorm : ‖path t - xStar‖ = t * ‖d‖ := by
    rw [hsub, norm_smul, Real.norm_of_nonneg ht_nonneg]
  have hinner :
      inner ℝ (∇ f xStar) (path t - xStar) = t * inner ℝ (∇ f xStar) d := by
    rw [hsub, inner_smul_right]
  have herr :
      f (path t) - (f xStar + inner ℝ (∇ f xStar) (path t - xStar)) ≤ (δ / 2) * t := by
    have hle :
        f (path t) - (f xStar + inner ℝ (∇ f xStar) (path t - xStar)) ≤
          c * ‖path t - xStar‖ :=
      le_trans (le_abs_self _) ht_small
    rw [hnorm] at hle
    have hratio : ‖d‖ / (‖d‖ + 1) ≤ (1 : ℝ) := by
      have hden : 0 < ‖d‖ + 1 := by positivity
      rw [div_le_iff₀ hden]
      nlinarith [norm_nonneg d]
    have hc_mul' : c * ‖d‖ ≤ δ / 2 := by
      have hne : (‖d‖ + 1 : ℝ) ≠ 0 := by positivity
      calc
        c * ‖d‖ = (δ / 2) * (‖d‖ / (‖d‖ + 1)) := by
          dsimp [c]
          field_simp [hne]
        _ ≤ (δ / 2) * 1 := by
          gcongr
        _ = δ / 2 := by ring
    have hc_mul :
        c * (t * ‖d‖) ≤ (δ / 2) * t := by
      calc
        c * (t * ‖d‖) = t * (c * ‖d‖) := by ring
        _ ≤ t * (δ / 2) := by
              gcongr
        _ = (δ / 2) * t := by ring
    exact hle.trans hc_mul
  have hmain :
      f xStar + inner ℝ (∇ f xStar) (path t - xStar) ≤ m - δ * t := by
    calc
      f xStar + inner ℝ (∇ f xStar) (path t - xStar)
          = (1 - t) * f xStar + t * (f xStar + inner ℝ (∇ f xStar) d) := by
              rw [hinner]
              ring
      _ ≤ (1 - t) * m + t * (f xStar + inner ℝ (∇ f xStar) d) := by
            gcongr
      _ = (1 - t) * m + t * (m - δ) := by
            congr 1
            dsimp [δ]
            ring
      _ = m - δ * t := by
            ring
  have hsplit :
      f (path t) =
        (f xStar + inner ℝ (∇ f xStar) (path t - xStar)) +
          (f (path t) - (f xStar + inner ℝ (∇ f xStar) (path t - xStar))) := by
    ring
  have hsum_le : f (path t) ≤ m - (δ / 2) * t := by
    rw [hsplit]
    linarith
  have hstrict : m - (δ / 2) * t < m := by
    nlinarith [hδ, ht.1]
  exact lt_of_le_of_lt hsum_le hstrict

/-- Let a nonempty finite family of functions be convex on the same feasible set `Q` and
differentiable at a feasible point `xStar`. The point `xStar` minimizes their pointwise
maximum on `Q` if and only if the pointwise maximum of their affine gradient models based
at `xStar` is everywhere on `Q` at least the objective value at `xStar`. -/
theorem isMinOn_maxTypeObjective_iff_affineModel_ge
    (Q : Set E) (fs : ι → E → ℝ) (xStar : E)
    (hconv : ∀ i : ι, ConvexOn ℝ Q (fs i))
    (hxStar : xStar ∈ Q)
    (hdiff : ∀ i : ι, DifferentiableAt ℝ (fs i) xStar) :
    IsMinOn (maxTypeObjective fs) Q xStar ↔
      ∀ x ∈ Q,
        maxTypeAffineApproximation fs xStar x ≥ maxTypeObjective fs xStar := by
  classical
  have hQ_convex : Convex ℝ Q := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hconv i).1
  rw [isMinOn_iff]
  constructor
  · intro hmin x hx
    -- If the affine max model drops below the objective at `xStar`, every component
    -- drops below `f(xStar)` along the corresponding segment for small positive times.
    by_contra hmodel
    have hmodel_lt : maxTypeAffineApproximation fs xStar x < maxTypeObjective fs xStar :=
      lt_of_not_ge hmodel
    have hlt_comp :
        ∀ i : ι, fs i xStar + inner ℝ (∇ (fs i) xStar) (x - xStar) < maxTypeObjective fs xStar := by
      intro i
      exact lt_of_le_of_lt
        (by
          rw [maxTypeAffineApproximation_apply]
          exact
            Finset.le_sup'
              (fun j : ι ↦ fs j xStar + inner ℝ (∇ (fs j) xStar) (x - xStar))
              (Finset.mem_univ i))
        hmodel_lt
    have hxStar_le :
        ∀ i : ι, fs i xStar ≤ maxTypeObjective fs xStar := by
      intro i
      rw [maxTypeObjective_apply]
      exact Finset.le_sup' (fun j : ι ↦ fs j xStar) (Finset.mem_univ i)
    have hall_lt :
        ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          ∀ i : ι, fs i (xStar + t • (x - xStar)) < maxTypeObjective fs xStar :=
      Filter.eventually_all.2 fun i ↦
        eventually_lt_max_of_affineApproximation_lt
          (hdiff i) (hxStar_le i) (hlt_comp i)
    have hIoc : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioc (0 : ℝ) 1 :=
      Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨t, hallt, ht⟩ := (hall_lt.and hIoc).exists
    have ht_nonneg : 0 ≤ t := le_of_lt ht.1
    -- Convexity keeps the chosen segment point inside the feasible set.
    have hxt : xStar + t • (x - xStar) ∈ Q := by
      have hsum : (1 - t) + t = (1 : ℝ) := by ring
      have hcomb :
          (1 - t) • xStar + t • x ∈ Q :=
        hQ_convex hxStar hx (sub_nonneg.mpr ht.2) ht_nonneg hsum
      have hpath_eq : xStar + t • (x - xStar) = (1 - t) • xStar + t • x := by
        simp [sub_eq_add_neg, add_comm, add_left_comm, add_smul, one_smul, neg_smul]
      rw [hpath_eq]
      exact hcomb
    have hmax_lt :
        maxTypeObjective fs (xStar + t • (x - xStar)) < maxTypeObjective fs xStar := by
      rw [maxTypeObjective_apply, Finset.sup'_lt_iff]
      intro i hi
      exact hallt i
    exact (not_lt_of_ge (hmin _ hxt)) hmax_lt
  · intro hmodel x hx
    -- Each component tangent model is dominated by the true component value, hence by the finite
    -- maximum objective at `x`.
    have hcomp :
        ∀ i : ι,
          gradientAffineModel (fs i) xStar x ≤ maxTypeObjective fs x := by
      intro i
      have hlower : gradientAffineModel (fs i) xStar x ≤ fs i x := by
        rw [firstOrderTaylorModelAt_apply]
        simpa only [InnerProductSpace.toDual_apply_apply] using
          (hconv i).firstOrder_of_hasFDerivAt (hdiff i).hasGradientAt.hasFDerivAt hxStar hx
      have hmax :
          fs i x ≤ maxTypeObjective fs x := by
        rw [maxTypeObjective_apply]
        exact Finset.le_sup' (fun j : ι ↦ fs j x) (Finset.mem_univ i)
      exact hlower.trans hmax
    have hle :
        maxTypeAffineApproximation fs xStar x ≤ maxTypeObjective fs x := by
      simpa [maxTypeAffineApproximation] using
        (maxTypeObjective_le_iff
          (fun i ↦ gradientAffineModel (fs i) xStar) x (maxTypeObjective fs x)).2 hcomp
    exact le_trans (hmodel x hx) hle

end ReasLib.Analysis.Convex
