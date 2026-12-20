/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import ReasLib.Topology.Connected.Punctured
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Coordinate estimates and convergence in the complex plane

A complex-valued map converges along a filter exactly when its real and
imaginary parts converge to the corresponding coordinates of its limit.
The proof uses the continuous linear equivalence between `ℂ` and
`ℝ × ℝ` and the convergence criterion for products.
-/

@[expose] public section

/-- A complex-valued function converges along a filter exactly when its real
and imaginary parts converge to the corresponding parts of the limit. -/
theorem Complex.tendsto_iff_re_im {ι : Type*} {F : Filter ι} {z : ι → ℂ} {p : ℂ} :
    Filter.Tendsto z F (nhds p) ↔
      Filter.Tendsto (fun i => (z i).re) F (nhds p.re) ∧
        Filter.Tendsto (fun i => (z i).im) F (nhds p.im) := by
  constructor
  · intro hz
    have hz' :
        Filter.Tendsto (fun i => Complex.equivRealProdCLM (z i))
          F (nhds (Complex.equivRealProdCLM p)) :=
      (Complex.equivRealProdCLM.continuous.tendsto p).comp hz
    have hprod :=
      (Prod.tendsto_iff
        (seq := fun i => Complex.equivRealProdCLM (z i))
        (f := F) (p := Complex.equivRealProdCLM p)).mp hz'
    exact ⟨hprod.1, hprod.2⟩
  · rintro ⟨hre, him⟩
    have hprod :
        Filter.Tendsto (fun i => Complex.equivRealProdCLM (z i))
          F (nhds (Complex.equivRealProdCLM p)) :=
      (Prod.tendsto_iff
        (seq := fun i => Complex.equivRealProdCLM (z i))
        (f := F) (p := Complex.equivRealProdCLM p)).mpr ⟨hre, him⟩
    have hz :=
      (Complex.equivRealProdCLM.symm.continuous.tendsto
        (Complex.equivRealProdCLM p)).comp hprod
    simpa using! hz

namespace Complex

/-- Horizontal coordinates in a disc lie in the projected interval. -/
theorem re_mem_Icc_of_norm_sub_le {z c : ℂ} {r : ℝ} (h : ‖z - c‖ ≤ r) :
    z.re ∈ Set.Icc (c.re - r) (c.re + r) := by
  have ha := abs_le.mp ((abs_re_le_norm _).trans h)
  rw [sub_re] at ha
  constructor <;> linarith

/-- A change of at most `r` in position changes absolute height by at most `r`. -/
theorem abs_im_mem_Icc_of_norm_sub_le {z c : ℂ} {r : ℝ} (h : ‖z - c‖ ≤ r) :
    |z.im| ∈ Set.Icc (|c.im| - r) (|c.im| + r) := by
  have ha := (abs_im_le_norm _).trans h
  rw [sub_im] at ha
  have hb := abs_le.mp ((abs_norm_sub_norm_le z.im c.im).trans (by
    rwa [Real.norm_eq_abs] : ‖z.im - c.im‖ ≤ r))
  simp only [Real.norm_eq_abs] at hb
  constructor <;> linarith

/-- Removing any point from a complex domain leaves a path-connected set. -/
theorem isPathConnected_sdiff_singleton {U : Set ℂ} (ho : IsOpen U)
    (hc : IsPreconnected U) {p : ℂ} (hp : p ∈ U) : IsPathConnected (U \ {p}) := by
  apply ho.isPathConnected_sdiff_singleton hc hp
  rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
  norm_num

end Complex
