/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Normed.CompactFiber
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Differentiability and derivative oscillation along compact fibers

Finite-order differentiability along a compact fiber holds on a common tube, and the
top iterated Fréchet derivative has uniformly small oscillation on a common norm ball.
-/

public section

open Filter
open scoped Topology

universe u v w

variable {Y : Type u} {X : Type v} {Z : Type w}
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace IsCompact

/-- Pointwise finite-order differentiability along a compact fiber holds on
one common tube around that fiber. -/
lemma exists_pos_forall_contDiffAt {m : ℕ} {g : Y × X → Z} {x : X} {K : Set Y}
    (hK : IsCompact K) (hg : ∀ y ∈ K, ContDiffAt ℝ m g (y, x)) :
    ∃ δ > 0, ∀ y ∈ K, ∀ h : X, ‖h‖ < δ → ContDiffAt ℝ m g (y, x + h) := by
  -- Pull each local differentiability neighborhood back along `(h,y) ↦ (y,x+h)`.
  apply hK.exists_pos_forall_of_eventually_nhds_zero
  intro y hy
  let φ : X × Y → Y × X := fun z ↦ (z.2, x + z.1)
  have hφ : Continuous φ :=
    continuous_snd.prodMk (continuous_const.add continuous_fst)
  have hφy : Tendsto φ (𝓝 (0, y)) (𝓝 (y, x)) :=
    hφ.tendsto' (0, y) (y, x) (by simp only [φ, add_zero])
  have hnear := (hg y hy).eventually (by simp)
  simpa only [φ] using hφy.eventually hnear

/-- On a compact fiber, the top iterated derivative has one common radius on
which its variation in the second coordinate is uniformly small. -/
lemma exists_pos_forall_iteratedFDeriv_sub_lt {m : ℕ} {g : Y × X → Z} {x : X}
    {K : Set Y} (hK : IsCompact K)
    (hg : ∀ y ∈ K, ContDiffAt ℝ m g (y, x)) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ y ∈ K, ∀ h : X, ‖h‖ < δ →
      ‖iteratedFDeriv ℝ m g (y, x + h) - iteratedFDeriv ℝ m g (y, x)‖ < c := by
  -- Uniformize continuity of the derivative difference, which vanishes at zero increment.
  apply hK.exists_pos_forall_of_eventually_nhds_zero
  intro y hy
  let φ : X × Y → Y × X := fun z ↦ (z.2, x + z.1)
  let ψ : X × Y → Y × X := fun z ↦ (z.2, x)
  have hφ : Continuous φ :=
    continuous_snd.prodMk (continuous_const.add continuous_fst)
  have hψ : Continuous ψ := continuous_snd.prodMk continuous_const
  have hφy : Tendsto φ (𝓝 (0, y)) (𝓝 (y, x)) :=
    hφ.tendsto' (0, y) (y, x) (by simp only [φ, add_zero])
  have hψy : Tendsto ψ (𝓝 (0, y)) (𝓝 (y, x)) :=
    hψ.tendsto' (0, y) (y, x) (by simp only [ψ])
  have hderiv := (hg y hy).continuousAt_iteratedFDeriv le_rfl
  have hshift : Tendsto (iteratedFDeriv ℝ m g ∘ φ)
      (𝓝 (0, y)) (𝓝 (iteratedFDeriv ℝ m g (y, x))) := by
    exact Filter.Tendsto.comp hderiv hφy
  have hbase : Tendsto (iteratedFDeriv ℝ m g ∘ ψ)
      (𝓝 (0, y)) (𝓝 (iteratedFDeriv ℝ m g (y, x))) := by
    exact Filter.Tendsto.comp hderiv hψy
  have hzero :
      Tendsto
        (fun z : X × Y ↦
          ‖iteratedFDeriv ℝ m g (z.2, x + z.1) -
            iteratedFDeriv ℝ m g (z.2, x)‖)
        (𝓝 (0, y)) (𝓝 0) := by
    simpa only [φ, ψ, Function.comp_apply, sub_self, norm_zero] using
      (hshift.sub hbase).norm
  exact hzero.eventually (Iio_mem_nhds hc)

end IsCompact
