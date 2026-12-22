/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Cancellation.FirstCancellation
import ReasLib.Geometry.DifferentialGeometry.Topology.Homology.Relative.PairVanishing
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Handle.Middle.Cancellation

open Set Filter

namespace DifferentialGeometry.Topology

open scoped Manifold ContDiff _root_.Topology

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

theorem exists_middle_cancel_step (I : ModelWithCorners ℝ (Fin n → ℝ) H) [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (h6 : 6 ≤ n)
    {f : M → ℝ} {a b : ℝ} (hf : MorseStrip I f a b)
    (hidx : ∀ x, f x ∈ Ioo a b → DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x →
      2 ≤ morseIndex I f x ∧ morseIndex I f x + 2 ≤ n)
    (hV₀ : SimplyConnectedSpace (f ⁻¹' {a})) (hV₁ : SimplyConnectedSpace (f ⁻¹' {b}))
    (hH : relHomologyVanishes (f ⁻¹' Icc a b) (Subtype.val ⁻¹' (f ⁻¹' {a})))
    {p₀ : M} (hp₀ : f p₀ ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f p₀) :
    ∃ g : M → ℝ, ModifiedWithin f a b g ∧ MorseStrip I g a b ∧
      (∀ x, g x ∈ Ioo a b → DifferentialGeometry.Topology.Morse.IsCriticalPointAt I g x →
        DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x ∧ morseIndex I g x = morseIndex I f x) ∧
      ∃ p, f p ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f p ∧ ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I g p := by
  classical
  have hS : ∃ k, ∃ x, f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x ∧ morseIndex I f x = k :=
    ⟨_, p₀, hp₀.1, hp₀.2, rfl⟩
  obtain ⟨x₀, hx₀, hcx₀, hx₀ℓ⟩ := Nat.find_spec hS
  set ℓ := Nat.find hS with hℓdef
  have hmin : ∀ x, f x ∈ Ioo a b → DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x → ℓ ≤ morseIndex I f x :=
    fun x hx hc => Nat.find_min' hS ⟨x, hx, hc, rfl⟩
  have hℓ2 : 2 ≤ ℓ := by rw [← hx₀ℓ]; exact (hidx x₀ hx₀ hcx₀).1
  obtain ⟨f₁, hmod₁, hf₁, hsame₁, ⟨B₀⟩⟩ := exists_blockConfig I hf hmin
  obtain ⟨B₁, -, hB₁tr, -⟩ := B₀.exists_transverse hf₁
  have hpre₁ : ∀ x, f₁ x ∈ Ioo a b ↔ f x ∈ Ioo a b := fun x =>
    Set.ext_iff.1 hmod₁.preimage_Ioo x
  have hx₀P : x₀ ∈ B₁.lowerIndexCriticalPoints := by
    rw [BlockConfig.mem_lowerIndexCriticalPoints, B₁.hcrit]
    exact ⟨⟨(hpre₁ x₀).2 hx₀, (hsame₁.1 x₀ hx₀).2 hcx₀⟩, (hsame₁.2 x₀ hx₀ hcx₀).trans hx₀ℓ⟩
  have hH₁ : relHomologyVanishes (f₁ ⁻¹' Icc a b) (Subtype.val ⁻¹' (f₁ ⁻¹' {a})) := by
    rw [hmod₁.preimage_singleton_left, hmod₁.preimage_Icc]; exact hH
  obtain ⟨v, hv⟩ := B₁.count_surjective hf₁ hB₁tr hℓ2 hH₁ (fun p => if p = x₀ then 1 else 0)
  have hgcd : ∑ q ∈ B₁.upperIndexCriticalPoints, B₁.count x₀ q * v q = 1 := by simpa using hv x₀ hx₀P
  have hidx₁ : ∀ x ∈ B₁.crit, morseIndex I f₁ x + 2 ≤ n := by
    intro x hx
    obtain ⟨hx1, hc1⟩ := (B₁.hcrit x).1 hx
    obtain ⟨hxf, hcf, heq⟩ := hsame₁.crit_of hmod₁ hx1 hc1
    rw [heq]; exact (hidx x hxf hcf).2
  obtain ⟨q', hq'⟩ : B₁.upperIndexCriticalPoints.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hgcd
    exact zero_ne_one hgcd
  have hℓn : ℓ + 3 ≤ n := by
    obtain ⟨hq'c, hq'i⟩ := (BlockConfig.mem_upperIndexCriticalPoints B₁).1 hq'
    have := hidx₁ q' hq'c
    omega
  have hV₀₁ : PathConnectedSpace (f₁ ⁻¹' {a}) := by
    rw [hmod₁.preimage_singleton_left]; infer_instance
  obtain ⟨f₂, hmod₂, hf₂, hsame₂, B₂, -, hB₂P, hB₂Q, hB₂tr, q, hqQ, hcount₂⟩ :=
    BlockConfig.exists_unit_count hf₁ B₁ hB₁tr hℓ2 hℓn hV₀₁ hx₀P ⟨v, hgcd⟩
  have hmod₁₂ := hmod₁.trans hmod₂
  have hsame₁₂ := hsame₁.trans hmod₁ hsame₂
  have hx₀P₂ : x₀ ∈ B₂.lowerIndexCriticalPoints := by rw [hB₂P]; exact hx₀P
  have hqQ₂ : q ∈ B₂.upperIndexCriticalPoints := by rw [hB₂Q]; exact hqQ
  have hV₀₂ : SimplyConnectedSpace (f₂ ⁻¹' {a}) := by
    rw [hmod₁₂.preimage_singleton_left]; exact hV₀
  have hV₁₂ : SimplyConnectedSpace (f₂ ⁻¹' {b}) := by
    rw [hmod₁₂.preimage_singleton_right]; exact hV₁
  have hidx₂ : ∀ x ∈ B₂.crit, morseIndex I f₂ x + 2 ≤ n := by
    intro x hx
    obtain ⟨hx1, hc1⟩ := (B₂.hcrit x).1 hx
    obtain ⟨hxf, hcf, heq⟩ := hsame₁₂.crit_of hmod₁₂ hx1 hc1
    rw [heq]; exact (hidx x hxf hcf).2
  obtain ⟨B₃, hB₃c, hB₃tr, hB₃one⟩ := B₂.exists_single_zero h6 hf₂ hℓ2 hℓn hidx₂ hV₀₂ hV₁₂
    hx₀P₂ hqQ₂ (hB₂tr x₀ hx₀P₂ q hqQ₂) hcount₂
  have hx₀P₃ : x₀ ∈ B₃.lowerIndexCriticalPoints := by rw [BlockConfig.lowerIndexCriticalPoints_eq_of_crit_eq B₂ hB₃c]; exact hx₀P₂
  have hqQ₃ : q ∈ B₃.upperIndexCriticalPoints := by rw [BlockConfig.upperIndexCriticalPoints_eq_of_crit_eq B₂ hB₃c]; exact hqQ₂
  obtain ⟨f₄, hmod₄, hf₄, hsame₄, a', b', ha', hb', hreg, hpair⟩ :=
    B₃.exists_isolated hf₂ hx₀P₃ hqQ₃ hB₃tr hB₃one
  obtain ⟨g, hmodg', hmodg, hg, hoff, hno⟩ :=
    exists_cancel_pair_strip_of_isCancellingPair I hf₄ ha'.le hb'.le hreg hpair
  have hmod₁₂₄ := hmod₁₂.trans hmod₄
  have hsame₁₂₄ := hsame₁₂.trans hmod₁₂ hsame₄
  refine ⟨g, hmod₁₂₄.trans hmodg, hg, fun x hx hc => ?_, x₀, hx₀, hcx₀, fun hc => ?_⟩
  · have hx₄ : f₄ x ∈ Ioo a b := (Set.ext_iff.1 hmodg.preimage_Ioo x).1 hx
    have hx₄' : f₄ x ∉ Ioo a' b' := fun h => hno x (hmodg'.mapsTo h) hc
    obtain ⟨-, hiff, hidxeq⟩ := hoff x hx₄'
    have hc₄ : DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₄ x := hiff.1 hc
    obtain ⟨-, hcf, heq⟩ := hsame₁₂₄.crit_of hmod₁₂₄ hx₄ hc₄
    exact ⟨hcf, (hidxeq hc₄).trans heq⟩
  · have hx₀₄ : f₄ x₀ ∈ Ioo a' b' ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₄ x₀ :=
      (hpair.2.1 x₀).1 (mem_pair_left x₀ q)
    exact hno x₀ (hmodg'.mapsTo hx₀₄.1) hc

end DifferentialGeometry.Topology
