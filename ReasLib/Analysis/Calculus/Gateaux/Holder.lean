/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gateaux.Integral
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Taylor remainder bounds for Hölder Gâteaux derivatives

On a convex subset of a real normed space, a Gâteaux derivative field with
Hölder constant γ and positive exponent p gives a first-order Taylor remainder
bounded by `γ / (p + 1)` times the distance between the two points to the
power p + 1. A continuous linear functional reduces the estimate to integration
of the scalar derivative along the joining segment.
-/

public section

open scoped Interval

variable {E G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- For a Gâteaux derivative field that is `(γ, p)`-Hölder on a convex set with `p > 0`,
the first-order Taylor remainder between two points of the set has norm at most
`(γ / (p + 1)) * ‖y - x‖ ^ (p + 1)`. -/
theorem holderRemainderBound
    {D : Set E} (F : E → G) (F' : E → E →L[ℝ] G)
    {x y : E}
    {γ p : NNReal}
    (hD_convex : Convex ℝ D)
    (hGateaux : ∀ z ∈ D, IsGateauxDerivativeWithinAt ℝ D F z (F' z))
    (hHolder : HolderOnWith γ p F' D)
    (hp : 0 < p)
    (hx : x ∈ D)
    (hy : y ∈ D) :
    ‖F y - F x - F' x (y - x)‖ ≤
      ((γ : ℝ) / ((p : ℝ) + 1)) * Real.rpow ‖y - x‖ ((p : ℝ) + 1) := by
  -- Scalarize the remainder with a dual functional chosen on the final error vector.
  let r : G := F y - F x - F' x (y - x)
  obtain ⟨g, hg_norm, hg_eval⟩ := exists_dual_vector'' (𝕜 := ℝ) r
  let φ : E → ℝ := fun z ↦ g (F z - F' x z)
  let ψ : E → E →L[ℝ] ℝ := fun z ↦ g.comp (F' z - F' x)
  have hpReal : 0 < (p : ℝ) := by exact_mod_cast hp
  have hF'cont : ContinuousOn F' D := hHolder.continuousOn hp
  have hψcont : ContinuousOn ψ D := by
    -- The scalarized derivative field inherits continuity from `F'` by CLM composition.
    exact ContinuousOn.clm_comp continuousOn_const (hF'cont.sub continuousOn_const)
  have hψhemi : ∀ z ∈ D, AlongLineWithinAt ContinuousWithinAt D ψ z := by
    intro z hz
    -- Use ambient continuity to obtain continuity along each line.
    exact alongLineWithinAt_of_continuousOn hz hψcont
  have hψgateaux : ∀ z ∈ D, IsGateauxDerivativeWithinAt ℝ D φ z (ψ z) := by
    intro z hz
    -- First subtract the frozen linear model, then compose with the chosen scalar functional.
    exact
      isGateauxDerivativeWithinAt_comp_clm
        (L := g)
        (isGateauxDerivativeWithinAt_sub_clm (A := F' x) (hGateaux z hz))
  have hsegment :
      g r = ∫ t in 0..1, ψ (x + t • (y - x)) (y - x) := by
    -- Apply the proved segment FTC theorem to the scalarized shifted map.
    have hFTC :=
      segmentIntegral_eq_sub
        (F := φ)
        (F' := ψ)
        hD_convex
        hψgateaux
        hψhemi
        hx
        hy
    have hleft : φ y - φ x = g r := by
      -- Rewrite the endpoint difference into the usual Taylor remainder.
      change g (F y - F' x y) - g (F x - F' x x) = g (F y - F x - F' x (y - x))
      calc
        g (F y - F' x y) - g (F x - F' x x) =
            (g (F y) - g ((F' x) y)) - (g (F x) - g ((F' x) x)) := by
              rw [map_sub, map_sub]
        _ = g (F y) - g (F x) - g ((F' x) y - (F' x) x) := by
              rw [map_sub]
              ring_nf
        _ = g (F y - F x) - g ((F' x) y - (F' x) x) := by
              rw [← map_sub]
        _ = g (F y - F x - F' x (y - x)) := by
              rw [← map_sub]
              congr 1
              rw [map_sub]
    calc
      g r = φ y - φ x := hleft.symm
      _ = ∫ t in 0..1, ψ (x + t • (y - x)) (y - x) := hFTC
  have hpointwise :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |ψ (x + t • (y - x)) (y - x)| ≤
          (γ : ℝ) * Real.rpow t (p : ℝ) * Real.rpow ‖y - x‖ ((p : ℝ) + 1) := by
    intro t ht
    have ht_nonneg : 0 ≤ t := ht.1
    have hseg_mem : x + t • (y - x) ∈ D := hD_convex.add_smul_sub_mem hx hy ht
    have hholder_t :
        ‖F' (x + t • (y - x)) - F' x‖ ≤
          (γ : ℝ) * dist (x + t • (y - x)) x ^ (p : ℝ) := by
      simpa [dist_eq_norm] using hHolder.dist_le hseg_mem hx
    have hdist :
        dist (x + t • (y - x)) x = t * ‖y - x‖ := by
      calc
        dist (x + t • (y - x)) x = ‖(x + t • (y - x)) - x‖ := by
          rw [dist_eq_norm]
        _ = ‖t • (y - x)‖ := by abel
        _ = t * ‖y - x‖ := by rw [norm_smul, Real.norm_of_nonneg ht_nonneg]
    calc
      |ψ (x + t • (y - x)) (y - x)| =
          ‖g ((F' (x + t • (y - x)) - F' x) (y - x))‖ := by
            simp [ψ, Real.norm_eq_abs]
      _ ≤ ‖g‖ * ‖(F' (x + t • (y - x)) - F' x) (y - x)‖ := by
        simpa using ContinuousLinearMap.le_opNorm g ((F' (x + t • (y - x)) - F' x) (y - x))
      _ ≤ ‖g‖ * (‖F' (x + t • (y - x)) - F' x‖ * ‖y - x‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖F' (x + t • (y - x)) - F' x‖ * ‖y - x‖) := by
        gcongr
      _ = ‖F' (x + t • (y - x)) - F' x‖ * ‖y - x‖ := by ring
      _ ≤ ((γ : ℝ) * dist (x + t • (y - x)) x ^ (p : ℝ)) * ‖y - x‖ := by
        gcongr
      _ = (γ : ℝ) * Real.rpow t (p : ℝ) * Real.rpow ‖y - x‖ ((p : ℝ) + 1) := by
        rw [hdist, Real.mul_rpow ht_nonneg (norm_nonneg _)]
        have hnormPow :
            Real.rpow ‖y - x‖ (p : ℝ) * ‖y - x‖ =
              Real.rpow ‖y - x‖ ((p : ℝ) + 1) := by
          by_cases hnorm : ‖y - x‖ = 0
          · have hp1ne : (p : ℝ) + 1 ≠ 0 := by linarith [hpReal]
            simp [hnorm, Real.zero_rpow hp1ne]
          · rw [← Real.rpow_one ‖y - x‖]
            simpa [add_comm, add_left_comm, add_assoc] using
              (Real.rpow_add
                (show 0 < ‖y - x‖ by
                  exact lt_of_le_of_ne (norm_nonneg _) (by simpa [eq_comm] using hnorm))
                (p : ℝ) 1).symm
        calc
          (γ : ℝ) * (Real.rpow t (p : ℝ) * Real.rpow ‖y - x‖ (p : ℝ)) * ‖y - x‖ =
              (γ : ℝ) * Real.rpow t (p : ℝ) * (Real.rpow ‖y - x‖ (p : ℝ) * ‖y - x‖) := by
                ring
          _ = (γ : ℝ) * Real.rpow t (p : ℝ) * Real.rpow ‖y - x‖ ((p : ℝ) + 1) := by
                rw [hnormPow]
  have hpPlusOne_ne : ((p : ℝ) + 1) ≠ 0 := by linarith
  have hIntegralRpow :
      ∫ t in 0..1, Real.rpow t (p : ℝ) = 1 / ((p : ℝ) + 1) := by
    have hnegOne : -1 < (p : ℝ) := by linarith
    calc
      ∫ t in 0..1, Real.rpow t (p : ℝ) =
          (1 ^ ((p : ℝ) + 1) - 0 ^ ((p : ℝ) + 1)) / ((p : ℝ) + 1) := by
            simpa using integral_rpow (a := (0 : ℝ)) (b := 1) (r := (p : ℝ)) (Or.inl hnegOne)
      _ = 1 / ((p : ℝ) + 1) := by
        rw [Real.one_rpow, Real.zero_rpow hpPlusOne_ne, sub_zero]
  let C : ℝ := Real.rpow ‖y - x‖ ((p : ℝ) + 1)
  have hsegmentCont :
      ContinuousOn
        (fun t ↦ ψ (x + t • (y - x)) (y - x))
        (Set.Icc (0 : ℝ) 1) :=
    segmentIntegrandContinuousOn_of_alongLine (F' := ψ) hD_convex hψhemi hx hy
  have habsInt :
      IntervalIntegrable
        (fun t ↦ |ψ (x + t • (y - x)) (y - x)|)
        MeasureTheory.volume
        0
        1 := by
    exact hsegmentCont.abs.intervalIntegrable_of_Icc zero_le_one
  have hupperCont :
      ContinuousOn
        (fun t : ℝ ↦ (γ : ℝ) * Real.rpow t (p : ℝ) * C)
        (Set.Icc (0 : ℝ) 1) := by
    have hrpowCont :
        ContinuousOn (fun t : ℝ ↦ Real.rpow t (p : ℝ)) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_id.rpow_const (fun _ _ ↦ Or.inr hpReal.le)
    intro t ht
    have hγ :
        ContinuousWithinAt (fun _ : ℝ ↦ (γ : ℝ)) (Set.Icc (0 : ℝ) 1) t :=
      continuousOn_const t ht
    have hrpowMulC :
        ContinuousWithinAt (fun s : ℝ ↦ C * Real.rpow s (p : ℝ)) (Set.Icc (0 : ℝ) 1) t :=
      (continuousOn_const.mul hrpowCont) t ht
    have hmul :
        ContinuousWithinAt
          (((fun _ : ℝ ↦ (γ : ℝ)) * fun s : ℝ ↦ C * Real.rpow s (p : ℝ)))
          (Set.Icc (0 : ℝ) 1)
          t :=
      hγ.mul hrpowMulC
    convert hmul using 1
    funext s
    simp [Pi.mul_apply, mul_comm, mul_assoc]
  have hupperInt :
      IntervalIntegrable
        (fun t : ℝ ↦ (γ : ℝ) * Real.rpow t (p : ℝ) * C)
        MeasureTheory.volume
        0
        1 := by
    exact hupperCont.intervalIntegrable_of_Icc zero_le_one
  -- Bound the scalar integral and evaluate the exact `t^p` primitive on `[0,1]`.
  calc
    ‖r‖ = |∫ t in 0..1, ψ (x + t • (y - x)) (y - x)| := by
      have hgr_nonneg : 0 ≤ g r := by simp [hg_eval]
      calc
        ‖r‖ = g r := hg_eval.symm
        _ = |g r| := by symm; exact abs_of_nonneg hgr_nonneg
        _ = |∫ t in 0..1, ψ (x + t • (y - x)) (y - x)| := by rw [hsegment]
    _ ≤ ∫ t in 0..1, |ψ (x + t • (y - x)) (y - x)| := by
      exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in 0..1, (γ : ℝ) * Real.rpow t (p : ℝ) * C := by
      exact intervalIntegral.integral_mono_on zero_le_one habsInt hupperInt hpointwise
    _ = ((γ : ℝ) / ((p : ℝ) + 1)) * C := by
      have hconstIntegral :
          ∫ t in 0..1, (γ : ℝ) * Real.rpow t (p : ℝ) * C =
            ((γ : ℝ) / ((p : ℝ) + 1)) * C := by
        have hrewrite :
            (fun t : ℝ ↦ (γ : ℝ) * Real.rpow t (p : ℝ) * C) =
              fun t : ℝ ↦ (γ : ℝ) * (Real.rpow t (p : ℝ) * C) := by
          funext t
          ring
        rw [hrewrite, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
          hIntegralRpow, div_eq_mul_inv]
        ring
      exact hconstIntegral
    _ = ((γ : ℝ) / ((p : ℝ) + 1)) * Real.rpow ‖y - x‖ ((p : ℝ) + 1) := by rfl
