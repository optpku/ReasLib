/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.GaussianBounds

/-! # Spatial shells for early-time heat and flux estimates

The shells have width equal to the heat scale. Their products with the first
half of the time interval cover the full integration domain in both estimates.
-/

open Gaussian MeasureTheory Set

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {V : Type*} [NormedAddCommGroup V]

def heatShell (t : ℝ) (x : V) (k : ℕ) : Set V :=
  {y | ((k : ℕ) : ℝ) * heatScale t ≤ ‖x - y‖ ∧
    ‖x - y‖ < (((k + 1 : ℕ) : ℝ) * heatScale t)}

variable [MeasurableSpace V] [BorelSpace V]

private theorem heatShell_meas (t : ℝ) (x : V) (k : ℕ) :
    MeasurableSet (heatShell t x k) := by
  have hnorm : Continuous (fun y : V ↦ ‖x - y‖) :=
    (continuous_const.sub continuous_id).norm
  exact (isClosed_le continuous_const hnorm).measurableSet.inter
    (isOpen_lt hnorm continuous_const).measurableSet

def shellCylinder (t : ℝ) (x : V) (k : ℕ) : Set (ℝ × V) :=
  Set.Ioc 0 (t / 2) ×ˢ heatShell t x k

theorem shellCylinder_measurable (t : ℝ) (x : V) (k : ℕ) :
    MeasurableSet (shellCylinder t x k) :=
  measurableSet_Ioc.prod (heatShell_meas t x k)

omit [MeasurableSpace V] [BorelSpace V] in
theorem mem_shell_union {t : ℝ} (ht : 0 < t) (x y : V) :
    y ∈ ⋃ k : ℕ, heatShell t x k := by
  let rho := heatScale t
  have hrho : 0 < rho := heatScale_pos ht
  let a : ℝ := ‖x - y‖ / rho
  have ha0 : 0 ≤ a := div_nonneg (norm_nonneg _) hrho.le
  let k : ℕ := ⌊a⌋₊
  have hklo : (k : ℝ) ≤ a := Nat.floor_le ha0
  have hkhi : a < (k : ℝ) + 1 := Nat.lt_floor_add_one a
  refine Set.mem_iUnion.2 ⟨k, ?_⟩
  constructor
  · exact (le_div_iff₀ hrho).1 hklo
  · have := (div_lt_iff₀ hrho).1 hkhi
    simpa only [Nat.cast_add, Nat.cast_one] using this

omit [MeasurableSpace V] [BorelSpace V] in
theorem earlySlab_sub {t : ℝ} (ht : 0 < t) (x : V) :
    (Set.Ioc 0 (t / 2) ×ˢ (Set.univ : Set V)) ⊆
      ⋃ k : ℕ, shellCylinder t x k := by
  rintro z ⟨hzs, -⟩
  obtain ⟨k, hyk⟩ := Set.mem_iUnion.mp (mem_shell_union ht x z.2)
  exact Set.mem_iUnion.2 ⟨k, hzs, hyk⟩

end DifferentialGeometry.Analysis.Parabolic.Euclidean
