/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Calculus.ContDiff.Matrix
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry
namespace Analysis

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

open scoped Matrix.Norms.Elementwise in
theorem contDiff_det_of_entries (N : X → Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ a b : Fin n, ContDiff ℝ ∞ (fun x => N x a b)) :
    ContDiff ℝ ∞ (fun x => (N x).det) := by
  exact (Matrix.contDiff_det (𝕜 := ℝ) (n := ∞)).comp
    (contDiff_pi.mpr fun i => contDiff_pi.mpr (hN i))

theorem contDiff_adjugate_of_entries (N : X → Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ a b : Fin n, ContDiff ℝ ∞ (fun x => N x a b)) (k l : Fin n) :
    ContDiff ℝ ∞ (fun x => (N x).adjugate k l) := by
  open Matrix.Norms.Elementwise in
    have h : ContDiff ℝ ∞ N := contDiff_pi.mpr fun i => contDiff_pi.mpr (hN i)
    exact contDiff_pi.mp (contDiff_pi.mp (Matrix.contDiff_adjugate.comp h) k) l

theorem contDiffAt_inv_of_entries (N : X → Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ a b : Fin n, ContDiff ℝ ∞ (fun x => N x a b)) {x₀ : X} (hx₀ : (N x₀).det ≠ 0)
    (k l : Fin n) :
    ContDiffAt ℝ ∞ (fun x => (N x)⁻¹ k l) x₀ := by
  exact Matrix.contDiffAt_inv_entry (A := N) (fun i j => (hN i j).contDiffAt) hx₀ k l

end Analysis
end DifferentialGeometry

end
