/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Group.Bounded

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology

variable {𝕜 P E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {m n : ℕ∞ω} {G : P → E → F} {A : Set P} {V : Set E}

namespace DifferentialGeometry.Analysis

theorem spatial_iteratedFDeriv_contDiffOn
    {G : P → E → F} {J : Set P} {V : Set E} (hV : IsOpen V)
    (hG : ContDiffOn 𝕜 ∞ (Function.uncurry G) (J ×ˢ V)) (r : ℕ) :
    ContDiffOn 𝕜 ∞ (fun p : P × E => iteratedFDeriv 𝕜 r (G p.1) p.2) (J ×ˢ V) :=
  hG.smooth_iteratedFDeriv_prodMk_right hV r

theorem exists_bound_spatial_iteratedFDeriv_on_compact
    {ι : Type*} [Finite ι] {G : ι → P → E → F} {J : Set P} {V K : ι → Set E}
    (hV : ∀ i, IsOpen (V i)) (hJc : IsCompact J)
    (hK : ∀ i, IsCompact (K i))
    (hKV : ∀ i, K i ⊆ V i)
    (hG : ∀ i, ContDiffOn 𝕜 n (Function.uncurry (G i)) (J ×ˢ V i))
    (k : ℕ) (hk : k ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ i t, t ∈ J → ∀ x ∈ K i, ‖iteratedFDeriv 𝕜 k (G i t) x‖ ≤ C := by
  let f := fun i (p : P × E) => iteratedFDeriv 𝕜 k (G i p.1) p.2
  have hc (i : ι) : ContinuousOn (f i) (J ×ˢ K i) :=
    ((hG i).iteratedFDeriv_snd (hV i) k (m := 0) (by simpa using hk)).continuousOn.mono
      (prod_mono_right (hKV i))
  have hcompact : IsCompact (⋃ i, f i '' (J ×ˢ K i)) :=
    isCompact_iUnion (fun i => (hJc.prod (hK i)).image_of_continuousOn (hc i))
  obtain ⟨C, hC, hbound⟩ := hcompact.isBounded.exists_pos_norm_le
  exact ⟨C, hC, fun i t ht x hx => hbound _ (mem_iUnion.mpr ⟨i, ⟨(t, x), ⟨ht, hx⟩, rfl⟩⟩)⟩

end DifferentialGeometry.Analysis
