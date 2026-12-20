/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Finite-coordinate ℓᵖ gauges

For positive real `p`, the finite-coordinate ℓᵖ gauge is the `1 / p` power of
the sum of the `p` powers of the absolute coordinates. It is continuous in
the Euclidean topology, including for `0 < p < 1`. The same formula defines
a nonnegative gauge on any finite family of selected coordinates, again
continuous for positive `p`.
-/

public section

open scoped BigOperators Topology

/-- The finite-coordinate ℓᵖ gauge is the `1 / p` power of the sum of
the `p` powers of the absolute coordinate values, including when `p < 1`. -/
theorem WithLp.norm_toLp_ofReal_eq_sum_abs_rpow {d : ℕ} (p : ℝ) (hp : 0 < p) (x : Fin d → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ = Real.rpow (∑ i, Real.rpow |x i| p) (1 / p) := by
  -- The positive-exponent formula for `PiLp` needs no triangle inequality.
  have hp' : 0 < (ENNReal.ofReal p).toReal := (ENNReal.toReal_ofReal hp.le).symm ▸ hp
  simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs, Real.rpow_eq_pow]
    using PiLp.norm_eq_sum hp' (WithLp.toLp (ENNReal.ofReal p) x)

/-- The positive-exponent ℓᵖ gauge is continuous in the
Euclidean topology, even for `0 < p < 1`. -/
lemma WithLp.continuous_euclidean_lpGauge {d : ℕ} {p : ℝ} (hp : 0 < p) :
    Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖WithLp.toLp (ENNReal.ofReal p) y.ofLp‖) := by
  -- Work in the fixed Euclidean topology and build the gauge by continuous scalar operations.
  simp only [WithLp.norm_toLp_ofReal_eq_sum_abs_rpow _ hp, Real.rpow_eq_pow]
  refine (Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).comp ?_
  refine continuous_finsetSum _ (fun i _ ↦ ?_)
  exact (Real.continuous_rpow_const hp.le).comp
    (((continuous_apply i).comp (PiLp.continuous_ofLp _ _)).abs)

/-- The nonnegative ℓᵖ gauge of selected coordinates. -/
@[expose] noncomputable def PiLp.coordinateGauge {ι κ : Type*} [Fintype κ]
    (e : κ → ι) (p : ℝ) (x : ι → ℝ) : ℝ := (∑ i, |x (e i)| ^ p) ^ (1 / p)

/-- A coordinate gauge is nonnegative. -/
lemma PiLp.coordinateGauge_nonneg {ι κ : Type*} [Fintype κ] (e : κ → ι)
    (p : ℝ) (x : ι → ℝ) : 0 ≤ PiLp.coordinateGauge e p x := by
  -- The sum and its real power are nonnegative.
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- A positive-exponent coordinate gauge is continuous. -/
lemma PiLp.continuous_coordinateGauge {ι κ : Type*} [Fintype κ] (e : κ → ι)
    {p : ℝ} (hp : 0 < p) : Continuous (PiLp.coordinateGauge e p) := by
  -- Positive powers are continuous even at zero.
  exact (continuous_finsetSum _ fun i _ ↦ (continuous_apply (e i)).abs.rpow_const
    (fun _ ↦ Or.inr hp.le)).rpow_const (fun _ ↦ Or.inr (div_nonneg zero_le_one hp.le))
