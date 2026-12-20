/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PathSpace
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Oscillation of continuous paths on compact intervals

At mesh `δ`, the oscillation of a path on `[0, N]` is the
supremum of the norms of its increments between times at distance
at most `δ`. The supremum is finite and bounds each such increment.
For a compact family of paths, every positive oscillation tolerance
admits a common positive mesh.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

public section

open Set ContinuousMap
open scoped NNReal Uniformity

noncomputable section

/-- The `NNReal` norms of increments on `[0, N]` whose time separation is at most `δ`. -/
@[expose] def BrownianPathSpace.oscillationValues (N : ℕ) (ω : BrownianPathSpace)
    (δ : NNReal) : Set NNReal :=
  {r | ∃ s t : Set.Icc (0 : NNReal) N, dist (s : NNReal) t ≤ δ ∧ r = ‖ω s - ω t‖₊}

/-- The maximal oscillation of one path on `[0, N]` at mesh `δ`. -/
@[expose] def compactIntervalOscillation (N : ℕ) (ω : BrownianPathSpace) (δ : NNReal) : NNReal :=
  sSup (BrownianPathSpace.oscillationValues N ω δ)

/-- The admissible increment norms on `[0, N]` are bounded above. -/
lemma BrownianPathSpace.bddAbove_oscillationValues (N : ℕ) (ω : BrownianPathSpace) (δ : NNReal) :
    BddAbove (BrownianPathSpace.oscillationValues N ω δ) := by
  let admissiblePairs : Set (Set.Icc (0 : NNReal) N × Set.Icc (0 : NNReal) N) :=
    {p | dist (p.1 : NNReal) p.2 ≤ δ}
  let oscillationValue : Set.Icc (0 : NNReal) N × Set.Icc (0 : NNReal) N → NNReal :=
    fun p ↦ ‖ω p.1 - ω p.2‖₊
  have hClosedPairs : IsClosed admissiblePairs := by
    -- Proof comment: the mesh condition is the inverse image of the closed ray `(-∞, δ]`.
    have hDistCont :
        Continuous fun p : Set.Icc (0 : NNReal) N × Set.Icc (0 : NNReal) N ↦
          dist (p.1 : NNReal) p.2 :=
      continuous_fst.subtype_val.dist continuous_snd.subtype_val
    exact isClosed_le hDistCont (continuous_const :
      Continuous fun _ : Set.Icc (0 : NNReal) N × Set.Icc (0 : NNReal) N ↦ (δ : ℝ))
  have hCompactPairs : IsCompact admissiblePairs := by
    -- Proof comment: the admissible-pair set is closed inside the compact square interval.
    simpa [admissiblePairs] using
      (isCompact_univ : IsCompact
        (Set.univ : Set (Set.Icc (0 : NNReal) N × Set.Icc (0 : NNReal) N))).inter_right
        hClosedPairs
  have hCompactImage : IsCompact (oscillationValue '' admissiblePairs) := by
    -- Proof comment: the oscillation value depends continuously on the chosen pair.
    exact hCompactPairs.image
      (((ω.continuous.comp continuous_fst.subtype_val).sub
        (ω.continuous.comp continuous_snd.subtype_val)).nnnorm)
  have hImageEq :
      oscillationValue '' admissiblePairs = BrownianPathSpace.oscillationValues N ω δ := by
    ext r
    constructor
    · rintro ⟨⟨s, t⟩, hp, rfl⟩
      exact ⟨s, t, hp, rfl⟩
    · rintro ⟨s, t, hst, rfl⟩
      exact ⟨⟨s, t⟩, hst, rfl⟩
  simpa [hImageEq] using hCompactImage.bddAbove

/-- Pointwise control on all admissible pairs bounds the corresponding
compact-interval oscillation. -/
lemma compactIntervalOscillation_le_of_forall (N : ℕ) (ω : BrownianPathSpace) (δ η : NNReal)
    (hη : ∀ s t : Set.Icc (0 : NNReal) N, dist (s : NNReal) t ≤ δ → ‖ω s - ω t‖₊ ≤ η) :
    compactIntervalOscillation N ω δ ≤ η := by
  -- Proof comment: every admissible oscillation value is bounded by `η`, hence so is the supremum.
  refine csSup_le ?_ ?_
  · refine ⟨0, ?_⟩
    refine ⟨⟨0, by simp⟩, ⟨0, by simp⟩, by simp, by simp⟩
  · intro r hr
    rcases hr with ⟨s, t, hst, rfl⟩
    exact hη s t hst

/-- Each admissible increment on `[0, N]` is bounded by the maximal
oscillation at the same mesh. -/
lemma BrownianPathSpace.nnnorm_sub_le_oscillation (N : ℕ) (ω : BrownianPathSpace) (δ : NNReal)
    (s t : Set.Icc (0 : NNReal) N) (hst : dist (s : NNReal) t ≤ δ) :
    ‖ω s - ω t‖₊ ≤ compactIntervalOscillation N ω δ := by
  -- Proof comment: the chosen increment is one of the values entering the supremum.
  refine le_csSup (BrownianPathSpace.bddAbove_oscillationValues N ω δ) ?_
  exact ⟨s, t, hst, rfl⟩

/-- A real norm bound yields the corresponding `NNReal` norm bound. -/
lemma nnnorm_le_of_norm_le {x : ℝ} {η : NNReal} (h : ‖x‖ ≤ η) : ‖x‖₊ ≤ η := by
  exact NNReal.coe_le_coe.mp h

/-- A compact family of paths admits a uniform compact-interval
oscillation modulus on each fixed interval `[0, N]`. -/
lemma BrownianPathSpace.exists_oscillation_le_of_isCompact (K : Set BrownianPathSpace) (hK : IsCompact K) :
    ∀ N : ℕ, ∀ η : NNReal, 0 < η → ∃ δ : NNReal, 0 < δ ∧
      ∀ ω ∈ K, compactIntervalOscillation N ω δ ≤ η := by
  intro N η hη
  let evalOnInterval : BrownianPathSpace × NNReal → ℝ := fun p ↦ p.1 p.2
  -- Evaluation is continuous on the compact product of the path family and the time interval.
  have hEvalUC : UniformContinuousOn evalOnInterval (K ×ˢ Set.Icc (0 : NNReal) N) :=
    (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuous_eval : Continuous fun p : BrownianPathSpace × NNReal ↦ p.1 p.2).continuousOn
  have hNear := hEvalUC (Metric.dist_mem_uniformity (show (0 : ℝ) < η from hη))
  change {p : (BrownianPathSpace × NNReal) × (BrownianPathSpace × NNReal) |
    dist (evalOnInterval p.1) (evalOnInterval p.2) < (η : ℝ)} ∈
      𝓤 (BrownianPathSpace × NNReal) ⊓
        Filter.principal ((K ×ˢ Set.Icc (0 : NNReal) N) ×ˢ (K ×ˢ Set.Icc (0 : NNReal) N)) at hNear
  rw [Filter.mem_inf_principal] at hNear
  obtain ⟨U, hU, V, hV, hUV⟩ := entourageProd_subset hNear
  obtain ⟨r, hr, hrV⟩ := Metric.mem_uniformity_dist.mp hV
  let δ : NNReal := ⟨r / 2, by positivity⟩
  refine ⟨δ, show (0 : ℝ) < r / 2 by positivity, ?_⟩
  intro ω hω
  refine compactIntervalOscillation_le_of_forall N ω δ η fun s t hst ↦ ?_
  have hst' : dist (s : NNReal) (t : NNReal) < r := hst.trans_lt (half_lt_self hr)
  -- The two paths are identical, so only the time coordinates need the metric radius.
  have hPair : ((ω, (s : NNReal)), (ω, (t : NNReal))) ∈ entourageProd U V :=
    mem_entourageProd.mpr ⟨refl_mem_uniformity hU, hrV hst'⟩
  have hClose : dist (ω s) (ω t) < (η : ℝ) :=
    hUV hPair ⟨⟨hω, s.2⟩, ⟨hω, t.2⟩⟩
  apply nnnorm_le_of_norm_le
  simpa only [Real.dist_eq, Real.norm_eq_abs] using hClose.le
