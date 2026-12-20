/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Calculus.PartialDeriv.MixedTimeSpace
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import ReasLib.Geometry.DifferentialGeometry.Tensor.Coordinates.ModelBasis
import Mathlib.Analysis.Calculus.FDeriv.Basic

noncomputable section

namespace DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]

def partialDeriv (i : Fin (Module.finrank ℝ E)) (u : E → ℝ) (y : E) : ℝ :=
  fderiv ℝ u y ((chartModelBasis E) i)

namespace partialDeriv

open scoped ContDiff

variable {x : E} {f g : E → ℝ}

/-- A chart partial is the velocity on the corresponding coordinate line. -/
theorem hasDerivAt_line (i : Fin (Module.finrank ℝ E)) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • chartModelBasis E i)) (partialDeriv i f x) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • chartModelBasis E i) (chartModelBasis E i) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add x).congr_deriv (one_smul ℝ _)
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)

theorem add (i : Fin (Module.finrank ℝ E))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_add hf hg]
  rfl

theorem sub (i : Fin (Module.finrank ℝ E))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_sub hf hg]
  rfl

theorem const_mul (i : Fin (Module.finrank ℝ E)) (c : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
  unfold partialDeriv
  rw [fderiv_const_mul hf c]
  simp [smul_apply, smul_eq_mul]

/-- Expand any directional derivative in the chart basis. -/
theorem fderiv_apply (f : E → ℝ) (x v : E) :
    fderiv ℝ f x v = ∑ i, (chartModelBasis E).repr v i * partialDeriv i f x := by
  conv_lhs => rw [← (chartModelBasis E).sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, partialDeriv]

theorem continuousOn_fderiv {P : Type*} [TopologicalSpace P] {s : Set P}
    {u : P → E → ℝ} {y : P → E}
    (h : ∀ i, ContinuousOn (fun p => partialDeriv i (u p) (y p)) s) :
    ContinuousOn (fun p => fderiv ℝ (u p) (y p)) s := by
  refine continuousOn_clm_apply.mpr fun v => ?_
  simp_rw [fderiv_apply]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (h i)

theorem mul (i : Fin (Module.finrank ℝ E))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  simpa using! (hasDerivAt_line i (hf.mul hg)).unique
    ((hasDerivAt_line i hf).mul (hasDerivAt_line i hg))

theorem sum {ι : Type*} {s : Finset ι} {u : ι → E → ℝ} (i : Fin (Module.finrank ℝ E))
    (hu : ∀ j ∈ s, DifferentiableAt ℝ (u j) x) :
    partialDeriv i (fun y => ∑ j ∈ s, u j y) x = ∑ j ∈ s, partialDeriv i (u j) x := by
  unfold partialDeriv
  rw [fderiv_fun_sum hu, sum_apply]

/-- Commutation in one chart direction, at an arbitrary time. -/
theorem time_commute (Φ : ℝ × E → ℝ) (i : Fin (Module.finrank ℝ E)) (t : ℝ) (x : E)
    (h : ContDiffAt ℝ ∞ Φ (t, x)) :
    HasDerivAt (fun s => partialDeriv i (fun y => Φ (s, y)) x)
      (partialDeriv i (fun y => deriv (fun s => Φ (s, y)) t) x) t :=
  ReasLib.TimeSpace.time_space_commute_at (h.of_le (by simp)) (chartModelBasis E i)

/-- A joint derivative in a chart with auxiliary parameters. -/
theorem contDiffAt_prod {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : P × E → ℝ} {p : P × E} {k n : ℕ∞ω} (h : ContDiffAt ℝ n Φ p)
    (hk : k + 1 ≤ n) (i : Fin (Module.finrank ℝ E)) :
    ContDiffAt ℝ k (fun q => partialDeriv i (fun y => Φ (q.1, y)) q.2) p :=
  (h.fderiv_prodMk_right hk).clm_apply contDiffAt_const

/-- On a chart, spatial differentiation preserves smoothness up to an
arbitrary parameter set, including a time interval with endpoints. -/
theorem contDiffWithinAt_prod {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : P × E → ℝ} {S : Set P} {U : Set E} {p : P × E} {k n : ℕ∞ω}
    (h : ContDiffWithinAt ℝ n Φ (S ×ˢ U) p) (hp : p ∈ S ×ˢ U) (hU : IsOpen U)
    (hk : k + 1 ≤ n) (i : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ k (fun q => partialDeriv i (fun y => Φ (q.1, y)) q.2) (S ×ˢ U) p :=
  (h.fderiv_prodMk_right hp hU hk).clm_apply contDiffWithinAt_const

theorem contDiffOn_prod {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : P × E → ℝ} {S : Set P} {U : Set E} (h : ContDiffOn ℝ ∞ Φ (S ×ˢ U))
    (hU : IsOpen U) (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun q => partialDeriv i (fun y => Φ (q.1, y)) q.2) (S ×ˢ U) :=
  fun p hp => contDiffWithinAt_prod (h p hp) hp hU (by simp) i

theorem contDiffOn {U : Set E} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U)
    (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (partialDeriv i f) U :=
  (hf.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const

/-- Spatial smoothness on the interior of the original domain. -/
theorem contDiffOn_interior {U : Set E} (hf : ContDiffOn ℝ ∞ f U) (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (partialDeriv i f) (interior U) :=
  contDiffOn (hf.mono interior_subset) isOpen_interior i

end partialDeriv

end DifferentialGeometry.Tensor.Coordinates
