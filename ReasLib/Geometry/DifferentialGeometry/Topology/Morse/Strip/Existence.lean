/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Strip.Defs
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Strip.Foundations.RelativePerturbation

namespace DifferentialGeometry.Topology

open scoped Manifold ContDiff _root_.Topology
open Set Filter MorseExistence

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

theorem exists_morseStrip (I : ModelWithCorners ℝ (Fin n → ℝ) H) [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ} (hab : a < b)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x, f x = a ∨ f x = b → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    ∃ g : M → ℝ, ModifiedWithin f a b g ∧ MorseStrip I g a b := by
  classical
  have hfc : Continuous f := hf.continuous
  obtain ⟨δ, hδ, hδab, hcollar⟩ : ∃ δ > 0, δ ≤ b - a ∧ ∀ x, f x ∈ Icc a b →
      (f x ≤ a + δ ∨ b - δ ≤ f x) → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x := by
    have hclosed : IsClosed {x | DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x} := by
      have := (isOpen_regular hf).isClosed_compl
      convert this using 1
      ext x; simp
    have hCrit : IsCompact (f ⁻¹' Icc a b ∩ {x | DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x}) :=
      hcompact.inter_right hclosed
    have hS : IsCompact (f '' (f ⁻¹' Icc a b ∩ {x | DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x})) := hCrit.image hfc
    have ha : a ∉ f '' (f ⁻¹' Icc a b ∩ {x | DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x}) := by
      rintro ⟨x, ⟨-, hx2⟩, hx3⟩; exact hreg x (Or.inl hx3) hx2
    have hb : b ∉ f '' (f ⁻¹' Icc a b ∩ {x | DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x}) := by
      rintro ⟨x, ⟨-, hx2⟩, hx3⟩; exact hreg x (Or.inr hx3) hx2
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhds_iff.1 (hS.isClosed.isOpen_compl.mem_nhds ha)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.mem_nhds_iff.1 (hS.isClosed.isOpen_compl.mem_nhds hb)
    refine ⟨min (min δ₁ δ₂ / 2) (b - a), by positivity, min_le_right _ _,
      fun x hx hx' hcrit => ?_⟩
    have hmem : f x ∈ f '' (f ⁻¹' Icc a b ∩ {x | DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x}) := ⟨x, ⟨hx, hcrit⟩, rfl⟩
    have hm1 : min (min δ₁ δ₂ / 2) (b - a) ≤ δ₁ / 2 := by
      refine (min_le_left _ _).trans ?_
      exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hm2 : min (min δ₁ δ₂ / 2) (b - a) ≤ δ₂ / 2 := by
      refine (min_le_left _ _).trans ?_
      exact div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    rcases hx' with h | h
    · refine h1 ?_ hmem
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1]
    · refine h2 ?_ hmem
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.2]
  set K' := f ⁻¹' Icc (a + δ / 2) (b - δ / 2) with hK'def
  set V' := f ⁻¹' Ioo (a + δ / 4) (b - δ / 4) with hV'def
  set R := f ⁻¹' Icc (a + δ / 4) (a + δ / 2) ∪ f ⁻¹' Icc (b - δ / 2) (b - δ / 4) with hRdef
  have hK' : IsCompact K' :=
    hcompact.of_isClosed_subset (isClosed_Icc.preimage hfc)
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hV' : IsOpen V' := isOpen_Ioo.preimage hfc
  have hR : IsCompact R := by
    refine hcompact.of_isClosed_subset
      ((isClosed_Icc.preimage hfc).union (isClosed_Icc.preimage hfc)) ?_
    rintro x (hx | hx)
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hK'V' : K' ⊆ V' := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hV'strip : V' ⊆ f ⁻¹' Ioo a b := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hRreg : ∀ x ∈ R, ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x := by
    rintro x (hx | hx)
    · exact hcollar x ⟨by linarith [hx.1], by linarith [hx.2]⟩ (Or.inl (by linarith [hx.2]))
    · exact hcollar x ⟨by linarith [hx.1], by linarith [hx.2]⟩ (Or.inr (by linarith [hx.1]))
  have hr : ∀ q : M, ∃ r > 0,
      Metric.closedBall (extChartAt I q q) r ⊆ (extChartAt I q).target := by
    intro q
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (extChartAt_target_mem_nhds (I := I) q)
    exact ⟨ε / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
  choose r hr0 hrT using hr
  obtain ⟨tR, -, htR⟩ := hR.elim_nhds_subcover
    (fun q => (chartAt H q).source ∩ extChartAt I q ⁻¹' Metric.ball (extChartAt I q q) (r q))
    (fun q _ => (isOpen_extChartAt_preimage q Metric.isOpen_ball).mem_nhds
      ⟨mem_chart_source H q, Metric.mem_ball_self (hr0 q)⟩)
  have hDcomp : ∀ q : M,
      IsCompact (R ∩ (extChartAt I q).symm '' Metric.closedBall (extChartAt I q q) (r q)) :=
    fun q => hR.inter_right ((isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm q).mono (hrT q))).isClosed
  have hDsub : ∀ q : M, R ∩ (extChartAt I q).symm '' Metric.closedBall (extChartAt I q q) (r q) ⊆
      (extChartAt I q).source := by
    rintro q x ⟨-, y, hy, rfl⟩; exact (extChartAt I q).map_target (hrT q hy)
  have hDnd : ∀ q : M,
      ∀ p ∈ R ∩ (extChartAt I q).symm '' Metric.closedBall (extChartAt I q q) (r q),
      DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f p → DifferentialGeometry.Topology.Morse.IsNondegenerateCriticalPointAt I f p :=
    fun q p hp hcrit => absurd hcrit (hRreg p hp.1)
  have hb : ∀ c : M, ∃ b : SmoothBumpFunction I c, c ∈ K' → tsupport b ⊆ V' := by
    intro c
    by_cases hc : c ∈ K'
    · obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) c).mem_iff.1
        (hV'.mem_nhds (hK'V' hc))
      exact ⟨b, fun _ => hb⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hc⟩
  choose bump hbump using hb
  obtain ⟨tB, htBK', htB⟩ := hK'.elim_nhds_subcover
    (fun c => (chartAt H c).source ∩
      extChartAt I c ⁻¹' Metric.ball (extChartAt I c c) ((bump c).rIn / 2))
    (fun c _ => (isOpen_extChartAt_preimage c Metric.isOpen_ball).mem_nhds
      ⟨mem_chart_source H c, Metric.mem_ball_self (by linarith [(bump c).rIn_pos])⟩)
  have hCBT : ∀ c : M, Metric.closedBall (extChartAt I c c) ((bump c).rIn / 2) ⊆
      (extChartAt I c).target := fun c y hy => (bump c).closedBall_subset
    ⟨Metric.closedBall_subset_closedBall
      (by linarith [(bump c).rIn_pos, (bump c).rIn_lt_rOut]) hy,
      by rw [ModelWithCorners.Boundaryless.range_eq_univ]; exact mem_univ _⟩
  have hCBcomp : ∀ c : M, IsCompact ((extChartAt I c).symm ''
      Metric.closedBall (extChartAt I c c) ((bump c).rIn / 2)) := fun c =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm c).mono (hCBT c))
  have hCBsub : ∀ c : M, (extChartAt I c).symm ''
      Metric.closedBall (extChartAt I c c) ((bump c).rIn / 2) ⊆ (extChartAt I c).source := by
    rintro c x ⟨y, hy, rfl⟩; exact (extChartAt I c).map_target (hCBT c hy)
  set τ := δ / (4 * (tB.card + 1)) with hτdef
  have hτ : 0 < τ := by positivity
  have hind : ∀ s : Finset M, ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ x, x ∉ (⋃ c ∈ s, Function.support (bump c)) → g x = f x) ∧
      (∀ x, |g x - f x| ≤ s.card * τ) ∧
      (∀ q ∈ tR, ∀ p ∈ R ∩ (extChartAt I q).symm '' Metric.closedBall (extChartAt I q q) (r q),
        DifferentialGeometry.Topology.Morse.IsCriticalPointAt I g p → DifferentialGeometry.Topology.Morse.IsNondegenerateCriticalPointAt I g p) ∧
      (∀ c ∈ s, ∀ p ∈ (extChartAt I c).symm ''
          Metric.closedBall (extChartAt I c c) ((bump c).rIn / 2),
        DifferentialGeometry.Topology.Morse.IsCriticalPointAt I g p → DifferentialGeometry.Topology.Morse.IsNondegenerateCriticalPointAt I g p) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨f, hf, fun x _ => rfl, fun x => by simp, fun q _ p hp => hDnd q p hp,
        fun c hc => absurd hc (Finset.notMem_empty c)⟩
    | insert c s hcs ih =>
      obtain ⟨g, hg, hgf, hgb, hgR, hgB⟩ := ih
      obtain ⟨g', hg', hg'g, hg'b, hg'old, hg'new⟩ := step hg
        (ι := {q // q ∈ tR} ⊕ {c' // c' ∈ s})
        (Cs := Sum.elim
          (fun q => R ∩ (extChartAt I q.1).symm '' Metric.closedBall (extChartAt I q.1 q.1) (r q.1))
          (fun c' => (extChartAt I c'.1).symm ''
            Metric.closedBall (extChartAt I c'.1 c'.1) ((bump c'.1).rIn / 2)))
        (cs := Sum.elim (fun q => q.1) (fun c' => c'.1))
        (by rintro (q | c'); exacts [hDcomp q.1, hCBcomp c'.1])
        (by rintro (q | c'); exacts [hDsub q.1, hCBsub c'.1])
        (by
          rintro (q | c') p hp hcrit
          · exact hgR q.1 q.2 p hp hcrit
          · exact hgB c'.1 c'.2 p hp hcrit)
        (bump c) (by linarith [(bump c).rIn_pos] : (bump c).rIn / 2 < (bump c).rIn) hτ
      refine ⟨g', hg', ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.set_biUnion_insert] at hx
        rw [hg'g x (fun h => hx (Or.inl h)), hgf x (fun h => hx (Or.inr h))]
      · intro x
        rw [Finset.card_insert_of_notMem hcs]
        calc |g' x - f x| = |(g' x - g x) + (g x - f x)| := by ring_nf
          _ ≤ |g' x - g x| + |g x - f x| := abs_add_le _ _
          _ ≤ τ + s.card * τ := add_le_add (hg'b x) (hgb x)
          _ = ((s.card + 1 : ℕ) : ℝ) * τ := by push_cast; ring
      · intro q hq p hp hcrit; exact hg'old (Sum.inl ⟨q, hq⟩) p hp hcrit
      · intro c' hc' p hp hcrit
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · exact hg'new p hp hcrit
        · exact hg'old (Sum.inr ⟨c', hc'⟩) p hp hcrit
  obtain ⟨g, hg, hgf, hgb, hgR, hgB⟩ := hind tB
  have hDclosed : IsClosed (⋃ c ∈ tB, tsupport (bump c)) :=
    isClosed_biUnion_finset fun c _ => isClosed_tsupport _
  have hDV' : (⋃ c ∈ tB, tsupport (bump c)) ⊆ V' := by
    intro x hx
    rw [mem_iUnion₂] at hx
    obtain ⟨c, hc, hx⟩ := hx
    exact hbump c (htBK' c hc) hx
  have hsuppD : (⋃ c ∈ tB, Function.support (bump c)) ⊆ ⋃ c ∈ tB, tsupport (bump c) :=
    iUnion₂_mono fun c _ => subset_tsupport _
  have hgfD : ∀ x, x ∉ (⋃ c ∈ tB, tsupport (bump c)) → g x = f x :=
    fun x hx => hgf x (fun h => hx (hsuppD h))
  have hgfnhds : ∀ x, x ∉ (⋃ c ∈ tB, tsupport (bump c)) → g =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hDclosed.isOpen_compl.mem_nhds hx] with y hy
    exact hgfD y hy
  have hbound : ∀ x, |g x - f x| < δ / 4 := by
    intro x
    refine (hgb x).trans_lt ?_
    have hc : (0 : ℝ) ≤ tB.card := Nat.cast_nonneg _
    rw [hτdef, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hmod : ModifiedWithin f a b g := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · exact hgfD x (fun h => hx (hV'strip (hDV' h)))
    · by_cases hxD : x ∈ ⋃ c ∈ tB, tsupport (bump c)
      · have hxV := hDV' hxD
        have := hbound x
        rw [abs_lt] at this
        exact ⟨by linarith [hxV.1], by linarith [hxV.2]⟩
      · rw [hgfD x hxD]; exact hx
  refine ⟨g, hmod, ⟨hg, hab, ?_, ?_, ?_⟩⟩
  · rw [hmod.preimage_Icc]; exact hcompact
  · intro x hx
    have hxs : x ∉ f ⁻¹' Ioo a b := fun h => by
      have := hmod.mapsTo h
      rcases hx with hx | hx
      · rw [hx] at this; exact lt_irrefl a this.1
      · rw [hx] at this; exact lt_irrefl b this.2
    have hxD : x ∉ ⋃ c ∈ tB, tsupport (bump c) := fun h => hxs (hV'strip (hDV' h))
    have hfx : f x = g x := (hgfD x hxD).symm
    unfold DifferentialGeometry.Topology.Morse.IsCriticalPointAt
    rw [(hgfnhds x hxD).mfderiv_eq]
    exact hreg x (by rwa [hfx])
  · intro x hx hcrit
    have hfx : f x ∈ Ioo a b := by
      by_contra h
      rw [hgfD x (fun hD => h (hV'strip (hDV' hD)))] at hx
      exact h hx
    by_cases hxK : x ∈ K'
    · have := htB hxK
      rw [mem_iUnion₂] at this
      obtain ⟨c, hc, hxc⟩ := this
      refine hgB c hc x ⟨extChartAt I c x, Metric.ball_subset_closedBall hxc.2,
        (extChartAt I c).left_inv (by rw [extChartAt_source]; exact hxc.1)⟩ hcrit
    · by_cases hxD : x ∈ ⋃ c ∈ tB, tsupport (bump c)
      · have hxV := hDV' hxD
        have hxR : x ∈ R := by
          simp only [hK'def, mem_preimage, mem_Icc, not_and_or, not_le] at hxK
          rcases hxK with h | h
          · exact Or.inl ⟨hxV.1.le, h.le⟩
          · exact Or.inr ⟨h.le, hxV.2.le⟩
        have := htR hxR
        rw [mem_iUnion₂] at this
        obtain ⟨q, hq, hxq⟩ := this
        exact hgR q hq x ⟨hxR, extChartAt I q x, Metric.ball_subset_closedBall hxq.2,
          (extChartAt I q).left_inv (by rw [extChartAt_source]; exact hxq.1)⟩ hcrit
      · exfalso
        have hcritf : DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x := by
          unfold DifferentialGeometry.Topology.Morse.IsCriticalPointAt at hcrit ⊢
          rwa [(hgfnhds x hxD).mfderiv_eq] at hcrit
        simp only [hK'def, mem_preimage, mem_Icc, not_and_or, not_le] at hxK
        refine hcollar x ⟨hfx.1.le, hfx.2.le⟩ ?_ hcritf
        rcases hxK with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)

end DifferentialGeometry.Topology
