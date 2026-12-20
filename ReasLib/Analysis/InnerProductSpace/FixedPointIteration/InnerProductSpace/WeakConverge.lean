/-
Copyright (c) 2025 Yifan Bai, Yantao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, fixed-point-iterations-in-lean, Yifan Bai, Yantao Li
Source: https://github.com/TTony2019/fixed-point-iterations-in-lean
-/
import ReasLib.Analysis.InnerProductSpace.FixedPointIteration.InnerProductSpace.liminf
import ReasLib.Analysis.InnerProductSpace.WeakSemicontinuity

/-!
# Weak convergence for fixed-point iteration

Weak convergence and its inner-product tests for sequences in real Hilbert spaces.
-/

open Filter Function
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The continuous linear functional sending `x` to the real inner product
`⟪x, a⟫_ℝ` with a fixed right argument `a`. -/
def cont_inner_left (a : H) : H →L[ℝ] ℝ where
  toFun := fun x ↦ ⟪x, a⟫_ℝ
  map_add' := by
    intro x y
    simp [inner_add_left]
  map_smul' := by
    intro c x
    simp [inner_smul_left]
  cont := by exact ((innerSL ℝ (E := H)).flip a).continuous

/-- The flipped topological dual pairing with the fixed-right inner product
functional at `y` evaluates to `⟪x, y⟫_ℝ`. -/
theorem topDualPairing_eq_inner [CompleteSpace H] (x y : H) :
    (topDualPairing ℝ H).flip x (cont_inner_left y) = ⟪x, y⟫_ℝ := by
  rewrite [LinearMap.flip_apply, topDualPairing_apply]
  rfl

/-- A sequence `x` converges weakly to `p` if its image under `toWeakSpace`
converges to the corresponding point in the canonical weak topology. -/
def WeakConverge (x : ℕ → H) (p : H) :=
  Tendsto ((toWeakSpace ℝ H) ∘ x) atTop (nhds ((toWeakSpace ℝ H) p))

/-- A sequence in a real Hilbert space converges weakly to `p` exactly when the
inner products against every fixed right argument converge to those of `p`. -/
theorem weakConverge_iff_inner_converge [CompleteSpace H] (x : ℕ → H) (p : H) :
    WeakConverge x p ↔ ∀ y : H, Tendsto (fun n ↦ ⟪x n, y⟫_ℝ) atTop (nhds ⟪p, y⟫_ℝ) := by
  simpa only [weakSeqTendsto_iff, WeakConverge, Function.comp_def] using
    (weakSeqTendsto_iff_forall_inner_tendsto (f := x) (fStar := p))

/-- A sequence in a real Hilbert space converges weakly to `p` exactly when the
inner products of `x n - p` against every fixed right argument tend to zero. -/
theorem weakConverge_iff_inner_converge' [CompleteSpace H] (x : ℕ → H) (p : H) :
    WeakConverge x p ↔ ∀ y : H, Tendsto (fun n ↦ ⟪x n - p, y⟫_ℝ) atTop (nhds 0) := by
  simpa only [weakSeqTendsto_iff, WeakConverge, Function.comp_def] using
    (WeakSpace.weakSeqTendsto_iff_forall_inner_sub_tendsto_zero (f := x) (fStar := p))

/-- A sequence in a real Hilbert space converges in norm to `p` exactly when it
converges weakly to `p` and its norms converge to `‖p‖`. -/
theorem strong_converge_iff_weak_norm_converge [CompleteSpace H] (x : ℕ → H) (p : H) :
    Tendsto x atTop (nhds p) ↔
      WeakConverge x p ∧ Tendsto (fun n ↦ ‖x n‖) atTop (nhds ‖p‖) :=
  InnerProductSpace.tendsto_iff_tendsto_weakly_and_tendsto_norm x p

/-- If `x` converges weakly to `x_lim` and `u` converges in norm to `u_lim` in a real
Hilbert space, then their termwise inner products converge to
`inner ℝ x_lim u_lim`. -/
theorem mix_convergence [CompleteSpace H]
    {x : ℕ → H} {x_lim : H} {u : ℕ → H} {u_lim : H} {h_wkconv_x : WeakConverge x x_lim}
    {h_conv_u : Tendsto u atTop (𝓝 u_lim)} :
    Tendsto (fun n ↦ inner ℝ (x n) (u n)) atTop (𝓝 (inner ℝ x_lim u_lim)) :=
  weakSeqTendsto.tendsto_inner_of_tendsto (weakSeqTendsto_iff.mpr h_wkconv_x) h_conv_u
