/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Attachment.ManifoldHandle.Embedding
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Attachment.ModelHandle
import ReasLib.Geometry.DifferentialGeometry.Topology.Homotopy.EquivUnder

/-! # Modifying a Morse function and retracting its lower sublevel

Insert a local modification in the Morse chart and compare its sublevels with the cell and
handle images. The collar homotopy yields a homotopy equivalence relative to the lower
sublevel. -/

namespace DifferentialGeometry.Topology.Morse

open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Homotopy
open scoped _root_.Topology _root_.Manifold ContDiff

noncomputable section

namespace ManifoldCellAttachment

open CellAttachment

def cellImage {n k : ℕ} (hk : k ≤ n) (c : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f) : Set M :=
  Set.range (cellEmbedding hk c data)

def cellAttachingMap {n k : ℕ} (hk : k ≤ n) (c : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f) :
    C(CellBoundary k, {x : M // x ∈ sublevel f (c - data.ε)}) :=
  ContinuousMap.mk (fun b => ⟨data.χ (cellMap (Real.sqrt (2 * data.ε)) (b : EuclideanSpace ℝ (Fin k))), by
    change f (data.χ (cellMap (Real.sqrt (2 * data.ε)) (b : EuclideanSpace ℝ (Fin k)))) ≤ c - data.ε
    have hn := data.normalForm_on (cellMap (Real.sqrt (2 * data.ε)) (b : EuclideanSpace ℝ (Fin k))) (by
      exact norm_cellMap_le hk data.ε data.R data.sqrt_two_epsilon_le_radius (b : EuclideanSpace ℝ (Fin k)) (le_of_eq b.2))
    rw [hn]
    have hf := morseNormalForm_cellMap hk c (Real.sqrt (2 * data.ε)) (b : EuclideanSpace ℝ (Fin k))
    rw [hf]
    have hnorm1 : ‖(b : EuclideanSpace ℝ (Fin k))‖ = 1 := b.2
    have hsq : (Real.sqrt (2 * data.ε)) ^ 2 = 2 * data.ε := by
      rw [Real.sq_sqrt (by exact mul_nonneg (by norm_num) (le_of_lt data.epsilon_pos))]
    rw [hsq, hnorm1]
    linarith⟩) (by
    have hcellCont : Continuous (fun b : CellBoundary k =>
        (cellMap (Real.sqrt (2 * data.ε)) (b : EuclideanSpace ℝ (Fin k)) : MorseModel n)) := by
      have hbcont : Continuous (cellBoundaryInclusion k) := by
        exact Continuous.subtype_mk continuous_subtype_val (by intro x; exact le_of_eq x.2)
      have hcell' : Continuous (fun x : ClosedCell k =>
          (cellMap (Real.sqrt (2 * data.ε)) (x : EuclideanSpace ℝ (Fin k)) : MorseModel n)) :=
        continuous_cellMap (Real.sqrt (2 * data.ε))
      have hcomp := hcell'.comp hbcont
      exact hcomp.congr (fun b => rfl)
    have hmap : Set.MapsTo (fun b : CellBoundary k =>
        (cellMap (Real.sqrt (2 * data.ε)) (b : EuclideanSpace ℝ (Fin k)) : MorseModel n))
        Set.univ data.χ.source := by
      intro b hb
      exact data.closedBall_subset_source (cellMap (Real.sqrt (2 * data.ε)) (b : EuclideanSpace ℝ (Fin k))) (by
        exact norm_cellMap_le hk data.ε data.R data.sqrt_two_epsilon_le_radius (b : EuclideanSpace ℝ (Fin k)) (le_of_eq b.2))
    have hχcont : ContinuousOn data.χ ((fun b : CellBoundary k =>
        (cellMap (Real.sqrt (2 * data.ε)) (b : EuclideanSpace ℝ (Fin k)) : MorseModel n)) '' Set.univ) :=
      data.χ.continuousOn_toFun.mono (by
        intro z hz
        rcases hz with ⟨b, hb, hbz⟩
        rw [← hbz]
        exact hmap trivial)
    have hcont : Continuous (fun b : CellBoundary k =>
        data.χ (cellMap (Real.sqrt (2 * data.ε)) (b : EuclideanSpace ℝ (Fin k)))) := by
      have hstep := ContinuousOn.comp' hχcont hcellCont.continuousOn (Set.mapsTo_image
        (fun b : CellBoundary k =>
          (cellMap (Real.sqrt (2 * data.ε)) (b : EuclideanSpace ℝ (Fin k)) : MorseModel n))
        Set.univ)
      exact (continuousOn_univ.mp hstep)
    exact Continuous.subtype_mk hcont (by
      intro b
      change f (data.χ (cellMap (Real.sqrt (2 * data.ε)) (b : EuclideanSpace ℝ (Fin k)))) ≤ c - data.ε
      have hn := data.normalForm_on (cellMap (Real.sqrt (2 * data.ε)) (b : EuclideanSpace ℝ (Fin k))) (by
        exact norm_cellMap_le hk data.ε data.R data.sqrt_two_epsilon_le_radius (b : EuclideanSpace ℝ (Fin k)) (le_of_eq b.2))
      rw [hn]
      have hf := morseNormalForm_cellMap hk c (Real.sqrt (2 * data.ε)) (b : EuclideanSpace ℝ (Fin k))
      rw [hf]
      have hnorm1 : ‖(b : EuclideanSpace ℝ (Fin k))‖ = 1 := b.2
      have hsq : (Real.sqrt (2 * data.ε)) ^ 2 = 2 * data.ε := by
        rw [Real.sq_sqrt (by exact mul_nonneg (by norm_num) (le_of_lt data.epsilon_pos))]
      rw [hsq, hnorm1]
      linarith))

theorem cocoreAttachingEmbedding_core_eq_cellAttachingMap {n k : ℕ} (hk : k ≤ n) (c r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hεr : Real.sqrt (2 * data.ε + 2 * r ^ 2) ≤ data.R)
    (b : CellBoundary k) :
    (cocoreAttachingEmbedding hk c data.ε r data (data.epsilon_pos) hεr
        (b, (⟨(0 : EuclideanSpace ℝ (Fin (n - k))), by simp⟩ : ClosedCell (n - k)))).1 =
      (cellAttachingMap hk c data b).1 := by
  dsimp [cocoreAttachingEmbedding, cellAttachingMap]
  congr 1
  exact cocoreModelPoint_core_eq hk data.ε r b

noncomputable def cellAdjunctionSpaceHomeomorphLowerUnion {n : ℕ} {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] (I : ModelWithCorners ℝ (MorseModel n) H)
    (f : M → ℝ) (hf : Continuous f)
    (c : ℝ) (k : ℕ) (hk : k ≤ n)
    (data : MorseChart n k hk c I f) :
    CellAdjunctionSpace k (cellAttachingMap hk c data) ≃ₜ
      {x : M // x ∈ sublevel f (c - data.ε) ∪ cellImage hk c data} := by
  let E : Set M := cellImage hk c data
  let c' : ClosedCell k → M := cellEmbedding hk c data
  let φ : CellBoundary k → {x : M // x ∈ sublevel f (c - data.ε)} := cellAttachingMap hk c data
  have hAdj : CellAdjunctionSpace k φ ≃ₜ
      {x : M // x ∈ sublevel f (c - data.ε) ∪ Set.range c'} := by
    refine cellAdjunctionHomeomorphUnionImage (n := k) (φ := φ) (c := c') ?hφ ?hc ?hcont ?hinterior ?hclosed
    · intro b
      rfl
    · intro x y hxy
      have hx : cellMap (Real.sqrt (2 * data.ε)) (x : EuclideanSpace ℝ (Fin k)) ∈
          {y : MorseModel n | morseNorm n y ≤ data.R} := by
        exact norm_cellMap_le hk data.ε data.R data.sqrt_two_epsilon_le_radius (x : EuclideanSpace ℝ (Fin k)) x.2
      have hy : cellMap (Real.sqrt (2 * data.ε)) (y : EuclideanSpace ℝ (Fin k)) ∈
          {y : MorseModel n | morseNorm n y ≤ data.R} := by
        exact norm_cellMap_le hk data.ε data.R data.sqrt_two_epsilon_le_radius (y : EuclideanSpace ℝ (Fin k)) y.2
      have hχ : (cellMap (Real.sqrt (2 * data.ε)) (x : EuclideanSpace ℝ (Fin k)) : MorseModel n) =
          (cellMap (Real.sqrt (2 * data.ε)) (y : EuclideanSpace ℝ (Fin k)) : MorseModel n) := by
        exact data.χ.injOn (data.closedBall_subset_source _ hx) (data.closedBall_subset_source _ hy) (by
          simpa [c', cellEmbedding] using hxy)
      exact cellMap_injective hk data.ε data.epsilon_pos hχ
    · have hc'cont : Continuous (fun x : ClosedCell k =>
          (cellMap (Real.sqrt (2 * data.ε)) (x : EuclideanSpace ℝ (Fin k)) : MorseModel n)) :=
        continuous_cellMap (Real.sqrt (2 * data.ε))
      have hmap : Set.MapsTo (fun x : ClosedCell k =>
          cellMap (Real.sqrt (2 * data.ε)) (x : EuclideanSpace ℝ (Fin k))) Set.univ data.χ.source := by
        intro x hx
        exact data.closedBall_subset_source (cellMap (Real.sqrt (2 * data.ε)) (x : EuclideanSpace ℝ (Fin k)))
          (norm_cellMap_le hk data.ε data.R data.sqrt_two_epsilon_le_radius (x : EuclideanSpace ℝ (Fin k)) x.2)
      have hcont : ContinuousOn (fun x : ClosedCell k =>
          data.χ (cellMap (Real.sqrt (2 * data.ε)) (x : EuclideanSpace ℝ (Fin k)))) Set.univ :=
        data.χ.continuousOn_toFun.comp hc'cont.continuousOn hmap
      change Continuous (fun x : ClosedCell k =>
        data.χ (cellMap (Real.sqrt (2 * data.ε)) (x : EuclideanSpace ℝ (Fin k))))
      exact (continuousOn_univ.mp hcont)
    · rw [Set.disjoint_left]
      intro x hxA hxB
      rcases hxA with ⟨y, hy, hxy⟩
      rcases hy with ⟨z, hz⟩
      have hfz : f x ≤ c - data.ε := by simpa [sublevel] using hxB
      have hxeq : x = data.χ (cellMap (Real.sqrt (2 * data.ε)) (z : EuclideanSpace ℝ (Fin k))) := by
        rw [← hxy]
        have hzval : (y : EuclideanSpace ℝ (Fin k)) = (z : EuclideanSpace ℝ (Fin k)) := by
          simpa [cellInteriorInclusion] using
            (congrArg (fun w : ClosedCell k => (w : EuclideanSpace ℝ (Fin k))) hz).symm
        dsimp [c', cellEmbedding]
        simp [hzval]
      have hfz' : f x = morseNormalForm hk c (cellMap (Real.sqrt (2 * data.ε)) (z : EuclideanSpace ℝ (Fin k))) := by
        rw [hxeq]
        rw [data.normalForm_on (cellMap (Real.sqrt (2 * data.ε)) (z : EuclideanSpace ℝ (Fin k))) (by
          exact norm_cellMap_le hk data.ε data.R data.sqrt_two_epsilon_le_radius (z : EuclideanSpace ℝ (Fin k)) (le_of_lt z.2))]
      have hnot : ¬ morseNormalForm hk c (cellMap (Real.sqrt (2 * data.ε)) (z : EuclideanSpace ℝ (Fin k))) ≤
          c - data.ε := by
        intro hn
        have hmem : (cellMap (Real.sqrt (2 * data.ε)) (z : EuclideanSpace ℝ (Fin k)) : MorseModel n) ∈
            (fun x : ClosedCell k => (cellMap (Real.sqrt (2 * data.ε)) (x : EuclideanSpace ℝ (Fin k)) : MorseModel n)) ''
              Set.range (cellInteriorInclusion k) := by
          refine ⟨cellInteriorInclusion k z, ?_, rfl⟩
          exact Set.mem_range.mpr ⟨z, rfl⟩
        exact (Set.disjoint_left.mp (cellInterior_disjoint hk c data.ε data.epsilon_pos)) hmem hn
      exact hnot (by rw [← hfz']; exact hfz)
    · exact isClosed_Iic.preimage hf
  exact hAdj

theorem range_handleEmbedding {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (hε : 0 < ε) (hr : 0 < r) :
    Set.range (handleEmbedding hk c ε r data) =
      data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1))) := by
  change Set.range (data.χ ∘ modelHandleMap hk ε r) =
    data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1)))
  rw [Set.range_comp]
  rw [modelHandleMap_range hk ε r hε hr]

open Classical in
def morseModifiedFunction {n k : ℕ} (hk : k ≤ n) (c ε δ R : ℝ)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ) (x : M) : ℝ :=
  if x ∈ χ.target then
    if χ.symm x ∈ {y : MorseModel n | morseNorm n y ≤ R} then
      modifiedNormalForm hk c ε δ (χ.symm x)
    else f x
  else f x

private lemma continuousOn_morseModifiedChartRep {n : ℕ}
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) :
    ContinuousOn (fun x : M => morseNorm n (χ.symm x)) χ.target := by
  have hnorm : Continuous (fun y : MorseModel n => morseNorm n y) := by
    dsimp [morseNorm]
    exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ))
  simpa [Function.comp_def] using
    (ContinuousOn.comp (hnorm.continuousOn : ContinuousOn (fun y : MorseModel n => morseNorm n y) Set.univ)
      χ.continuousOn_invFun (by intro x hx; trivial))

private lemma isOpen_morseModifiedRegion_lt {n : ℕ}
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (a : ℝ) :
    IsOpen {x : M | x ∈ χ.target ∧ morseNorm n (χ.symm x) < a} := by
  have hset : {x : M | x ∈ χ.target ∧ morseNorm n (χ.symm x) < a} =
      χ.target ∩ (fun x : M => morseNorm n (χ.symm x)) ⁻¹' {y : ℝ | y < a} := by
    ext x
    simp
  rw [hset]
  exact (continuousOn_morseModifiedChartRep χ).isOpen_inter_preimage χ.open_target
    (isOpen_lt continuous_id continuous_const)

private lemma isOpen_morseModifiedRegion_gt {n : ℕ}
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (a : ℝ) :
    IsOpen {x : M | x ∈ χ.target ∧ a < morseNorm n (χ.symm x) ^ 2} := by
  have hset : {x : M | x ∈ χ.target ∧ a < morseNorm n (χ.symm x) ^ 2} =
      χ.target ∩ (fun x : M => morseNorm n (χ.symm x) ^ 2) ⁻¹' {y : ℝ | a < y} := by
    ext x
    simp
  rw [hset]
  have hcontSq : ContinuousOn (fun x : M => morseNorm n (χ.symm x) ^ 2) χ.target := by
    have hc := continuousOn_morseModifiedChartRep χ
    exact (ContinuousOn.mul hc hc).congr (fun _ _ => by simp only [pow_two, Pi.mul_apply])
  exact hcontSq.isOpen_inter_preimage χ.open_target (isOpen_lt continuous_const continuous_id)

theorem contMDiff_morseModifiedFunction {n k : ℕ} (hk : k ≤ n) (c ε δ R rΦ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hR : 4 * ε + 9 * δ ^ 2 / 4 < R ^ 2)
    (hΦr : 4 * ε + 9 * δ ^ 2 / 4 < rΦ ^ 2) (hRpos : 0 < R) (hΦpos : 0 < rΦ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ (MorseModel n) H)
    [T2Space M] (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (χ : OpenPartialHomeomorph (MorseModel n) M)
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source)
    (hχsymmOn : ContMDiffOn I 𝓘(ℝ, MorseModel n) (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ.symm
      (χ '' Metric.ball (0 : MorseModel n) rΦ)) :
    ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseModifiedFunction (M := M) hk c ε δ R χ f) := by
  let g : M → ℝ := morseModifiedFunction (M := M) hk c ε δ R χ f
  let ball : Set (MorseModel n) := {y : MorseModel n | morseNorm n y ≤ R}
  have hballComp : IsCompact ball := by
    have hclosed : IsClosed ball := by
      have hcont : Continuous (fun y : MorseModel n => morseNorm n y) := by
        exact (continuous_norm.comp
          (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ))).congr
            (fun _ => rfl)
      have hpre : IsClosed ((fun y : MorseModel n => morseNorm n y) ⁻¹' Set.Iic R) :=
        by simpa using (hcont.continuousOn.preimage_isClosed_of_isClosed isClosed_univ isClosed_Iic)
      change IsClosed ((fun y : MorseModel n => morseNorm n y) ⁻¹' Set.Iic R)
      exact hpre
    have hbounded : Bornology.IsBounded ball := by
      rw [Metric.isBounded_iff]
      refine ⟨2 * R, ?_⟩
      intro x hx y hy
      have hx' : ‖x‖ ≤ R := le_trans (morseNorm_piNorm_le x) hx
      have hy' : ‖y‖ ≤ R := le_trans (morseNorm_piNorm_le y) hy
      rw [dist_eq_norm]
      exact le_trans (norm_sub_le x y) (by nlinarith only [hx', hy'])
    exact Metric.isCompact_iff_isClosed_bounded.2 ⟨hclosed, hbounded⟩
  have hχballClosed : IsClosed (χ '' ball) := by
    have hmap : Set.MapsTo χ ball χ.target := by intro y hy; exact χ.map_source (hχsource y hy)
    have hcont : ContinuousOn χ ball := χ.continuousOn_toFun.mono hχsource
    exact (hballComp.image_of_continuousOn hcont).isClosed
  classical
  intro x
  by_cases hx : x ∈ χ.target
  · by_cases hball : morseNorm n (χ.symm x) < min R rΦ
    · have hy : χ.symm x ∈ Metric.ball (0 : MorseModel n) rΦ := by
        have hlt : morseNorm n (χ.symm x) < rΦ := lt_of_lt_of_le hball (min_le_right R rΦ)
        have hsup : ‖χ.symm x‖ ≤ morseNorm n (χ.symm x) := morseNorm_piNorm_le (χ.symm x)
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt hsup hlt
      have hxball : x ∈ χ '' Metric.ball (0 : MorseModel n) rΦ := by
        refine ⟨χ.symm x, hy, ?_⟩
        exact χ.right_inv hx
      have hmdAt : ContMDiffAt I 𝓘(ℝ, MorseModel n) (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ.symm x := by
        have hopen : IsOpen (χ '' (Metric.ball (0 : MorseModel n) rΦ ∩ χ.source)) := by
          exact χ.isOpen_image_of_subset_source (IsOpen.inter Metric.isOpen_ball χ.open_source)
            (by intro y hy; exact hy.2)
        have hpre : χ.symm x ∈ Metric.ball (0 : MorseModel n) rΦ ∩ χ.source :=
          ⟨hy, χ.map_target hx⟩
        have hxball' : x ∈ χ '' (Metric.ball (0 : MorseModel n) rΦ ∩ χ.source) :=
          ⟨χ.symm x, hpre, χ.right_inv hx⟩
        have hballNhds : χ '' Metric.ball (0 : MorseModel n) rΦ ∈ nhds x :=
          Filter.mem_of_superset (hopen.mem_nhds hxball') (by
            intro z hz
            exact Set.image_mono (by intro y hy; exact hy.1) hz)
        exact (hχsymmOn x hxball).contMDiffAt hballNhds
      have hmdModified : ContMDiffAt I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          (fun z : M => modifiedNormalForm hk c ε δ (χ.symm z)) x := by
        have hgAt : ContMDiffAt 𝓘(ℝ, MorseModel n) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
            (modifiedNormalForm hk c ε δ) (χ.symm x) :=
          (contDiff_modifiedNormalForm hk c ε δ hδ).contMDiff.contMDiffAt
        exact ContMDiffAt.comp (x := x) (g := modifiedNormalForm hk c ε δ) (f := χ.symm)
          (hg := hgAt) (hf := hmdAt)
      have hS₁mem : {x : M | x ∈ χ.target ∧ morseNorm n (χ.symm x) < min R rΦ} ∈ nhds x :=
        (isOpen_morseModifiedRegion_lt χ (min R rΦ)).mem_nhds ⟨hx, hball⟩
      have hagree : g =ᶠ[nhds x] (fun z : M => modifiedNormalForm hk c ε δ (χ.symm z)) := by
        refine Filter.eventuallyEq_of_mem hS₁mem ?_
        intro z hz
        dsimp [g, morseModifiedFunction]
        rw [ite_eq_left hz.1]
        have hle : morseNorm n (χ.symm z) ≤ R := le_of_lt (lt_of_lt_of_le hz.2 (min_le_left R rΦ))
        rw [ite_eq_left hle]
      exact (ContMDiffAt.congr_of_eventuallyEq hmdModified hagree)
    · have hmin_nonneg : 0 ≤ min R rΦ := le_min (le_of_lt hRpos) (le_of_lt hΦpos)
      have hge : min R rΦ ≤ morseNorm n (χ.symm x) := le_of_not_gt hball
      have hge' : min (R ^ 2) (rΦ ^ 2) ≤ morseNorm n (χ.symm x) ^ 2 := by
        have hsq : (min R rΦ) ^ 2 ≤ morseNorm n (χ.symm x) ^ 2 := by
          simpa [pow_two] using (mul_self_le_mul_self hmin_nonneg hge)
        have hmin_sq : min (R ^ 2) (rΦ ^ 2) ≤ (min R rΦ) ^ 2 := by
          by_cases hr : R ≤ rΦ
          · rw [min_eq_left hr, min_eq_left (sq_le_sq.mpr (by
              have h1 : |R| = R := abs_of_nonneg (le_of_lt hRpos)
              have h2 : |rΦ| = rΦ := abs_of_nonneg (le_of_lt hΦpos)
              rw [h1, h2]
              exact hr))]
          · have hlt : rΦ < R := lt_of_not_ge hr
            rw [min_eq_right (sq_le_sq.mpr (by
              have h1 : |rΦ| = rΦ := abs_of_nonneg (le_of_lt hΦpos)
              have h2 : |R| = R := abs_of_nonneg (le_of_lt hRpos)
              rw [h1, h2]
              exact le_of_lt hlt)), min_eq_right (le_of_lt hlt)]
        exact le_trans hmin_sq hsq
      have hthr : 4 * ε + 9 * δ ^ 2 / 4 < min (R ^ 2) (rΦ ^ 2) := by
        exact lt_min (by nlinarith only [hR]) (by nlinarith only [hΦr])
      have hgt : 4 * ε + 9 * δ ^ 2 / 4 < morseNorm n (χ.symm x) ^ 2 := by
        nlinarith only [hthr, hge']
      have hS₂mem : {x : M | x ∈ χ.target ∧ 4 * ε + 9 * δ ^ 2 / 4 < morseNorm n (χ.symm x) ^ 2} ∈ nhds x :=
        (isOpen_morseModifiedRegion_gt χ (4 * ε + 9 * δ ^ 2 / 4)).mem_nhds ⟨hx, hgt⟩
      have hagree : g =ᶠ[nhds x] f := by
        refine Filter.eventuallyEq_of_mem hS₂mem ?_
        intro z hz
        dsimp [g, morseModifiedFunction]
        rw [ite_eq_left hz.1]
        by_cases hle : morseNorm n (χ.symm z) ≤ R
        · rw [ite_eq_left hle]
          have hmod : modifiedNormalForm hk c ε δ (χ.symm z) = morseNormalForm hk c (χ.symm z) :=
            modifiedNormalForm_eq_of_modulation_zero hk c ε δ
              (modMu_mul_modGamma_eq_zero_of_norm_gt hk ε δ hε hδ hz.2)
          rw [hmod]
          simpa [χ.right_inv hz.1] using (hnorm (χ.symm z) hle).symm
        · rw [ite_eq_right hle]
      exact (ContMDiffAt.congr_of_eventuallyEq (hf x) hagree)
  · have houtside : {x : M | x ∉ χ '' ball} ∈ nhds x := by
      exact (isOpen_compl_iff.mpr hχballClosed).mem_nhds (by
        intro hxmem
        rcases hxmem with ⟨y, hy, hyx⟩
        exact hx (by
          have : y ∈ χ.source := hχsource y hy
          rw [← hyx]
          exact χ.map_source this))
    have hagree : g =ᶠ[nhds x] f := by
      refine Filter.eventuallyEq_of_mem houtside ?_
      intro z hz
      dsimp [g, morseModifiedFunction]
      by_cases hzt : z ∈ χ.target
      · rw [ite_eq_left hzt]
        have hle' : ¬ morseNorm n (χ.symm z) ≤ R := by
          intro hle
          apply hz
          exact ⟨χ.symm z, hle, χ.right_inv hzt⟩
        rw [ite_eq_right hle']
      · rw [ite_eq_right hzt]
    exact (ContMDiffAt.congr_of_eventuallyEq (hf x) hagree)

theorem sublevel_upper_identity_morseModifiedFunction {n k : ℕ} (hk : k ≤ n) (c ε δ R : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hδε : 9 * δ ^ 2 < 4 * ε)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y) :
    {x : M | morseModifiedFunction (M := M) hk c ε δ R χ f x ≤ c + ε} =
      sublevel f (c + ε) := by
  ext x
  constructor
  · intro hx
    by_cases hxt : x ∈ χ.target
    · by_cases hb : morseNorm n (χ.symm x) ≤ R
      · have hg : morseModifiedFunction (M := M) hk c ε δ R χ f x =
            modifiedNormalForm hk c ε δ (χ.symm x) := by
          simp [morseModifiedFunction, hxt, hb]
        have hmod : modifiedNormalForm hk c ε δ (χ.symm x) ≤ c + ε := by
          rw [← hg]
          exact hx
        have hup := modifiedNormalForm_sublevel_upper hk c ε δ hε hδ hδε
        have hf : morseNormalForm hk c (χ.symm x) ≤ c + ε := (Set.ext_iff.mp hup (χ.symm x)).1 hmod
        change f x ≤ c + ε
        rw [← χ.right_inv hxt]
        rw [hnorm (χ.symm x) hb]
        exact hf
      · change f x ≤ c + ε
        simpa [morseModifiedFunction, hxt, hb] using hx
    · change f x ≤ c + ε
      simpa [morseModifiedFunction, hxt] using hx
  · intro hx
    by_cases hxt : x ∈ χ.target
    · by_cases hb : morseNorm n (χ.symm x) ≤ R
      · dsimp [morseModifiedFunction]
        rw [ite_eq_left hxt, ite_eq_left hb]
        exact le_trans (modifiedNormalForm_le_f hk c ε δ hε (χ.symm x)) (by
          rw [← hnorm (χ.symm x) hb]
          rw [χ.right_inv hxt]
          exact hx)
      · dsimp [morseModifiedFunction]
        rw [ite_eq_left hxt, ite_eq_right hb]
        exact hx
    · dsimp [morseModifiedFunction]
      rw [ite_eq_right hxt]
      exact hx

private lemma isClosed_chartBallImage {n : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] (χ : OpenPartialHomeomorph (MorseModel n) M) (R : ℝ)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source) :
    IsClosed (χ '' {y : MorseModel n | morseNorm n y ≤ R}) := by
  let ball : Set (MorseModel n) := {y : MorseModel n | morseNorm n y ≤ R}
  have hclosed : IsClosed ball := by
    have hcont : Continuous (fun y : MorseModel n => morseNorm n y) := by
      exact (continuous_norm.comp
        (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ))).congr
          (fun _ => rfl)
    have hpre : IsClosed ((fun y : MorseModel n => morseNorm n y) ⁻¹' Set.Iic R) :=
      by simpa using (hcont.continuousOn.preimage_isClosed_of_isClosed isClosed_univ isClosed_Iic)
    change IsClosed ((fun y : MorseModel n => morseNorm n y) ⁻¹' Set.Iic R)
    exact hpre
  have hbounded : Bornology.IsBounded ball := by
    rw [Metric.isBounded_iff]
    refine ⟨2 * R, ?_⟩
    intro x hx y hy
    have hx' : ‖x‖ ≤ R := le_trans (morseNorm_piNorm_le x) hx
    have hy' : ‖y‖ ≤ R := le_trans (morseNorm_piNorm_le y) hy
    rw [dist_eq_norm]
    exact le_trans (norm_sub_le x y) (by nlinarith only [hx', hy'])
  have hballComp : IsCompact ball := Metric.isCompact_iff_isClosed_bounded.2 ⟨hclosed, hbounded⟩
  have hmap : Set.MapsTo χ ball χ.target := by intro y hy; exact χ.map_source (hχsource y hy)
  have hcont : ContinuousOn χ ball := χ.continuousOn_toFun.mono hχsource
  exact (hballComp.image_of_continuousOn hcont).isClosed

theorem morseModifiedFunction_le_f {n k : ℕ} (hk : k ≤ n) (c ε δ R : ℝ) (hε : 0 < ε)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y) :
    ∀ x : M, morseModifiedFunction (M := M) hk c ε δ R χ f x ≤ f x := by
  intro x
  by_cases hxt : x ∈ χ.target
  · by_cases hb : morseNorm n (χ.symm x) ≤ R
    · dsimp [morseModifiedFunction]
      rw [ite_eq_left hxt, ite_eq_left hb]
      exact le_trans (modifiedNormalForm_le_f hk c ε δ hε (χ.symm x)) (by
        rw [← hnorm (χ.symm x) hb]
        rw [χ.right_inv hxt])
    · dsimp [morseModifiedFunction]
      rw [ite_eq_left hxt, ite_eq_right hb]
  · dsimp [morseModifiedFunction]
    rw [ite_eq_right hxt]

theorem isCompact_strip_morseModifiedFunction {n k : ℕ} (hk : k ≤ n) (c ε δ R a : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hδε : 9 * δ ^ 2 < 4 * ε) (hεa : ε ≤ a)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hf : Continuous f)
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y)
    (hg : Continuous (morseModifiedFunction (M := M) hk c ε δ R χ f))
    (hcomp : IsCompact (f ⁻¹' Set.Icc (c - a) (c + a))) :
    IsCompact ((morseModifiedFunction (M := M) hk c ε δ R χ f) ⁻¹'
      Set.Icc (c - ε) (c + ε)) := by
  let g : M → ℝ := morseModifiedFunction (M := M) hk c ε δ R χ f
  have hle : ∀ x : M, g x ≤ f x := by
    intro x
    exact morseModifiedFunction_le_f (M := M) hk c ε δ R hε χ f hnorm x
  have hup : {x : M | g x ≤ c + ε} = sublevel f (c + ε) :=
    sublevel_upper_identity_morseModifiedFunction (M := M) hk c ε δ R hε hδ hδε χ f hnorm
  have hsub : g ⁻¹' Set.Icc (c - ε) (c + ε) ⊆ f ⁻¹' Set.Icc (c - ε) (c + ε) := by
    intro x hx
    constructor
    · exact le_trans hx.1 (hle x)
    · have hg2 : g x ≤ c + ε := hx.2
      have hmem : x ∈ sublevel f (c + ε) := by
        rw [← hup]
        exact hg2
      exact hmem
  have hfsub : f ⁻¹' Set.Icc (c - ε) (c + ε) ⊆ f ⁻¹' Set.Icc (c - a) (c + a) := by
    intro x hx
    constructor
    · exact le_trans (by linarith) hx.1
    · exact le_trans hx.2 (by linarith)
  have hfcomp : IsCompact (f ⁻¹' Set.Icc (c - ε) (c + ε)) :=
    hcomp.of_isClosed_subset (isClosed_Icc.preimage hf) hfsub
  exact hfcomp.of_isClosed_subset (isClosed_Icc.preimage hg) hsub

theorem no_critical_point_morseModifiedFunction {n k : ℕ} (hk : k ≤ n) (c ε δ R rΦ a : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hδε : 9 * δ ^ 2 < 4 * ε)
    (hR : 4 * ε + 9 * δ ^ 2 / 4 < R ^ 2)
    (hΦr : 4 * ε + 9 * δ ^ 2 / 4 < rΦ ^ 2) (hRpos : 0 < R) (hΦpos : 0 < rΦ)
    (hεa : ε ≤ a)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    (I : ModelWithCorners ℝ (MorseModel n) H) (f : M → ℝ) (p : M)
    (χ : OpenPartialHomeomorph (MorseModel n) M)
    (hχ0 : χ 0 = p)
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source)
    (hχsymmOn : ContMDiffOn I 𝓘(ℝ, MorseModel n) (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ.symm
      (χ '' Metric.ball (0 : MorseModel n) rΦ))
    (hχon : ContMDiffOn 𝓘(ℝ, MorseModel n) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ
      (Metric.ball (0 : MorseModel n) rΦ))
    (hreg : ∀ x : M, f x ∈ Set.Icc (c - a) (c + a) → x = p ∨ ¬ IsCriticalPointAt I f x)
    {x : M} (hx : morseModifiedFunction (M := M) hk c ε δ R χ f x ∈
      Set.Icc (c - ε) (c + ε)) :
    ¬ IsCriticalPointAt I (morseModifiedFunction (M := M) hk c ε δ R χ f) x := by
  let g : M → ℝ := morseModifiedFunction (M := M) hk c ε δ R χ f
  let ball : Set (MorseModel n) := {y : MorseModel n | morseNorm n y ≤ R}
  change g x ∈ Set.Icc (c - ε) (c + ε) at hx
  have hχballClosed : IsClosed (χ '' ball) := by
    simpa [ball] using isClosed_chartBallImage (M := M) χ R hχsource
  classical
  intro hcrit
  change IsCriticalPointAt I g x at hcrit
  change mfderiv I 𝓘(ℝ, ℝ) g x = 0 at hcrit
  have hfval : f x ∈ Set.Icc (c - a) (c + a) := by
    have hle : g x ≤ f x :=
      morseModifiedFunction_le_f (M := M) hk c ε δ R hε χ f hnorm x
    have hup : {x : M | g x ≤ c + ε} = sublevel f (c + ε) :=
      sublevel_upper_identity_morseModifiedFunction (M := M) hk c ε δ R hε hδ hδε χ f hnorm
    constructor
    · exact le_trans (le_trans (by linarith) hx.1) hle
    · have hmem : x ∈ sublevel f (c + ε) := by
        rw [← hup]
        exact hx.2
      exact le_trans hmem (by linarith)
  rcases hreg x hfval with hxp | hfreg
  · exfalso
    have h0norm : morseNorm n (0 : MorseModel n) = 0 := by
      dsimp [morseNorm]
      simp
    have h0src : (0 : MorseModel n) ∈ χ.source := hχsource 0 (by
      rw [h0norm]
      exact le_of_lt hRpos)
    have hgp : g p = c - 3 / 2 * ε := by
      rw [← hχ0]
      dsimp [g, morseModifiedFunction]
      rw [ite_eq_left (χ.map_source h0src)]
      have hinner : morseNorm n (χ.symm (χ 0)) ≤ R := by
        rw [χ.left_inv h0src]
        rw [h0norm]
        exact le_of_lt hRpos
      rw [ite_eq_left hinner]
      rw [χ.left_inv h0src]
      exact modifiedNormalForm_zero hk c ε δ hε hδ
    have hlt : g p < c - ε := by linarith
    have hx1 : c - ε ≤ g p := by simpa [hxp] using hx.1
    exact (not_lt_of_ge hx1) hlt
  · by_cases hxball : x ∈ χ '' ball
    · by_cases hbig : 4 * ε + 9 * δ ^ 2 / 4 < morseNorm n (χ.symm x) ^ 2
      · have hxt : x ∈ χ.target := by
          rcases hxball with ⟨y, hy, hxy⟩
          rw [← hxy]
          exact χ.map_source (hχsource y hy)
        have hO₂mem : {x : M | x ∈ χ.target ∧ 4 * ε + 9 * δ ^ 2 / 4 < morseNorm n (χ.symm x) ^ 2} ∈
            nhds x :=
          (isOpen_morseModifiedRegion_gt χ (4 * ε + 9 * δ ^ 2 / 4)).mem_nhds ⟨hxt, hbig⟩
        have hagree : g =ᶠ[nhds x] f := by
          refine Filter.eventuallyEq_of_mem hO₂mem ?_
          intro z hz
          dsimp [g, morseModifiedFunction]
          rw [ite_eq_left hz.1]
          by_cases hle : morseNorm n (χ.symm z) ≤ R
          · rw [ite_eq_left hle]
            have hmod : modifiedNormalForm hk c ε δ (χ.symm z) = morseNormalForm hk c (χ.symm z) :=
              modifiedNormalForm_eq_of_modulation_zero hk c ε δ
                (modMu_mul_modGamma_eq_zero_of_norm_gt hk ε δ hε hδ hz.2)
            rw [hmod]
            simpa [χ.right_inv hz.1] using (hnorm (χ.symm z) hle).symm
          · rw [ite_eq_right hle]
        have hcritf : IsCriticalPointAt I f x := by
          have hmd : mfderiv I 𝓘(ℝ, ℝ) f x = mfderiv I 𝓘(ℝ, ℝ) g x :=
            Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) hagree.symm
          change mfderiv I 𝓘(ℝ, ℝ) f x = 0
          rw [hmd]
          exact hcrit
        exact hfreg hcritf
      · have hxt : x ∈ χ.target := by
          rcases hxball with ⟨y, hy, hxy⟩
          rw [← hxy]
          exact χ.map_source (hχsource y hy)
        have hnorm_le : morseNorm n (χ.symm x) ^ 2 ≤ 4 * ε + 9 * δ ^ 2 / 4 := le_of_not_gt hbig
        have hRlt : morseNorm n (χ.symm x) < R := by
          have hsq : morseNorm n (χ.symm x) ^ 2 < R ^ 2 :=
            lt_of_le_of_lt hnorm_le (by nlinarith only [hR])
          have habs := sq_lt_sq.mp hsq
          rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (le_of_lt hRpos)] at habs
        have hΦlt : morseNorm n (χ.symm x) < rΦ := by
          have hsq : morseNorm n (χ.symm x) ^ 2 < rΦ ^ 2 :=
            lt_of_le_of_lt hnorm_le (by nlinarith only [hΦr])
          have habs := sq_lt_sq.mp hsq
          rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (le_of_lt hΦpos)] at habs
        have hO₃mem : {x : M | x ∈ χ.target ∧ morseNorm n (χ.symm x) < R} ∩
            {x : M | x ∈ χ.target ∧ morseNorm n (χ.symm x) < rΦ} ∈ nhds x :=
          (IsOpen.inter (isOpen_morseModifiedRegion_lt χ R)
            (isOpen_morseModifiedRegion_lt χ rΦ)).mem_nhds ⟨⟨hxt, hRlt⟩, ⟨hxt, hΦlt⟩⟩
        have hagree : g =ᶠ[nhds x] (fun z : M => modifiedNormalForm hk c ε δ (χ.symm z)) := by
          refine Filter.eventuallyEq_of_mem hO₃mem ?_
          intro z hz
          dsimp [g, morseModifiedFunction]
          rw [ite_eq_left hz.1.1]
          rw [ite_eq_left (le_of_lt hz.1.2)]
        have hy' : χ.symm x ∈ Metric.ball (0 : MorseModel n) rΦ := by
          have hsup : ‖χ.symm x‖ ≤ morseNorm n (χ.symm x) := morseNorm_piNorm_le (χ.symm x)
          rw [Metric.mem_ball, dist_zero_right]
          exact lt_of_le_of_lt hsup hΦlt
        have hleft : (χ ∘ χ.symm) =ᶠ[nhds x] id := by
          refine Filter.eventuallyEq_of_mem (χ.open_target.mem_nhds hxt) ?_
          intro z hz
          exact χ.right_inv hz
        have hright : (χ.symm ∘ χ) =ᶠ[nhds (χ.symm x)] id := by
          have hy'' : χ.symm x ∈ Metric.ball (0 : MorseModel n) rΦ ∩ χ.source :=
            ⟨hy', hχsource (χ.symm x) (le_of_lt hRlt)⟩
          have hmem : Metric.ball (0 : MorseModel n) rΦ ∩ χ.source ∈ nhds (χ.symm x) :=
            (IsOpen.inter Metric.isOpen_ball χ.open_source).mem_nhds hy''
          refine Filter.eventuallyEq_of_mem hmem ?_
          intro z hz
          exact χ.left_inv hz.2
        have hσmd : MDifferentiableAt I 𝓘(ℝ, MorseModel n) χ.symm x := by
          have hxball' : x ∈ χ '' Metric.ball (0 : MorseModel n) rΦ := by
            refine ⟨χ.symm x, hy', ?_⟩
            exact χ.right_inv hxt
          have hopen : IsOpen (χ '' (Metric.ball (0 : MorseModel n) rΦ ∩ χ.source)) := by
            exact χ.isOpen_image_of_subset_source (IsOpen.inter Metric.isOpen_ball χ.open_source)
              (by intro y hy; exact hy.2)
          have hpre : χ.symm x ∈ Metric.ball (0 : MorseModel n) rΦ ∩ χ.source :=
            ⟨hy', hχsource (χ.symm x) (le_of_lt hRlt)⟩
          have hxball'' : x ∈ χ '' (Metric.ball (0 : MorseModel n) rΦ ∩ χ.source) :=
            ⟨χ.symm x, hpre, χ.right_inv hxt⟩
          have hballNhds : χ '' Metric.ball (0 : MorseModel n) rΦ ∈ nhds x :=
            Filter.mem_of_superset (hopen.mem_nhds hxball'') (by
              intro z hz
              exact Set.image_mono (by intro y hy; exact hy.1) hz)
          exact ((hχsymmOn x hxball').contMDiffAt hballNhds).mdifferentiableAt (by norm_num)
        have hτmd : MDifferentiableAt 𝓘(ℝ, MorseModel n) I χ (χ.symm x) := by
          exact ((hχon (χ.symm x) hy').contMDiffAt (Metric.isOpen_ball.mem_nhds hy')).mdifferentiableAt
            (by norm_num)
        have hh : ContMDiffAt 𝓘(ℝ, MorseModel n) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
            (modifiedNormalForm hk c ε δ) (χ.symm x) :=
          (contDiff_modifiedNormalForm hk c ε δ hδ).contMDiff.contMDiffAt
        have htrans := isCriticalPointAt_iff_fderiv_of_localInverse (I := I)
          (σ := χ.symm) (τ := χ) (h := modifiedNormalForm hk c ε δ)
          hleft hright hσmd hτmd hh
        have hstrip : modifiedNormalForm hk c ε δ (χ.symm x) ∈ Set.Icc (c - ε) (c + ε) := by
          have hgx : g x = modifiedNormalForm hk c ε δ (χ.symm x) := hagree.eq_of_nhds
          rw [← hgx]
          exact hx
        have hcrit' : IsCriticalPointAt I (fun z : M => modifiedNormalForm hk c ε δ (χ.symm z)) x := by
          have hmd : mfderiv I 𝓘(ℝ, ℝ) (fun z : M => modifiedNormalForm hk c ε δ (χ.symm z)) x =
              mfderiv I 𝓘(ℝ, ℝ) g x :=
            Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) hagree.symm
          change mfderiv I 𝓘(ℝ, ℝ) (fun z : M => modifiedNormalForm hk c ε δ (χ.symm z)) x = 0
          rw [hmd]
          exact hcrit
        have hfd : fderiv ℝ (modifiedNormalForm hk c ε δ) (χ.symm x) = 0 := htrans.1 hcrit'
        exact (modifiedNormalForm_no_critical_point_in_strip hk c ε δ hε hδ hstrip) hfd
    · have houtside : {x : M | x ∉ χ '' ball} ∈ nhds x := by
        exact (isOpen_compl_iff.mpr hχballClosed).mem_nhds hxball
      have hagree : g =ᶠ[nhds x] f := by
        refine Filter.eventuallyEq_of_mem houtside ?_
        intro z hz
        dsimp [g, morseModifiedFunction]
        by_cases hzt : z ∈ χ.target
        · rw [ite_eq_left hzt]
          have hle' : ¬ morseNorm n (χ.symm z) ≤ R := by
            intro hle
            apply hz
            exact ⟨χ.symm z, hle, χ.right_inv hzt⟩
          rw [ite_eq_right hle']
        · rw [ite_eq_right hzt]
      have hcritf : IsCriticalPointAt I f x := by
        have hmd : mfderiv I 𝓘(ℝ, ℝ) f x = mfderiv I 𝓘(ℝ, ℝ) g x :=
          Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) hagree.symm
        change mfderiv I 𝓘(ℝ, ℝ) f x = 0
        rw [hmd]
        exact hcrit
      exact hfreg hcritf

/-! ## Retraction of the modified sublevel -/

open Classical in
noncomputable def morseModifiedRetraction {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (x : M) : M :=
  if x ∈ χ '' {y : MorseModel n | morseNorm n y ≤ R} then
    χ (modifiedCollarRetraction hk c ε (χ.symm x))
  else x

open Classical in
noncomputable def morseModifiedRetractionHomotopy {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (t : ℝ) (x : M) : M :=
  if x ∈ χ '' {y : MorseModel n | morseNorm n y ≤ R} then
    χ (modifiedCollarHomotopy hk c ε t (χ.symm x))
  else x

theorem continuousOn_morseModifiedRetraction {n k : ℕ} (hk : k ≤ n) (c ε δ R : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hR : 4 * ε + 9 * δ ^ 2 / 4 < R ^ 2)
    {M : Type} [TopologicalSpace M] [T2Space M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hg : Continuous (morseModifiedFunction (M := M) hk c ε δ R χ f))
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source) :
    ContinuousOn (morseModifiedRetraction (M := M) hk c ε R χ)
      {x : M | morseModifiedFunction (M := M) hk c ε δ R χ f x ≤ c - ε} := by
  let g : M → ℝ := morseModifiedFunction (M := M) hk c ε δ R χ f
  let ball : Set (MorseModel n) := {y : MorseModel n | morseNorm n y ≤ R}
  let C₁ : Set M := χ '' ball
  let S₁ : Set M := {x : M | g x ≤ c - ε} ∩ C₁
  let S₂ : Set M := {x : M | g x ≤ c - ε} ∩ {x : M | x ∉ χ '' {y : MorseModel n | morseNorm n y < R}}
  have hC₁closed : IsClosed C₁ := by
    simpa [C₁, ball] using isClosed_chartBallImage (M := M) χ R hχsource
  have hIntOpen : IsOpen (χ '' {y : MorseModel n | morseNorm n y < R}) := by
    have hcont : Continuous (fun y : MorseModel n => morseNorm n y) := by
      exact (continuous_norm.comp
        (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ))).congr
          (fun _ => rfl)
    exact χ.isOpen_image_of_subset_source (isOpen_lt hcont continuous_const)
      (by intro y hy; exact hχsource y (le_of_lt hy))
  have hS₁closed : IsClosed S₁ := by
    dsimp [S₁]
    exact IsClosed.inter (isClosed_le hg continuous_const) hC₁closed
  have hS₂closed : IsClosed S₂ := by
    dsimp [S₂]
    exact IsClosed.inter (isClosed_le hg continuous_const) (isClosed_compl_iff.mpr hIntOpen)
  have hC₁target : C₁ ⊆ χ.target := by
    intro x hx
    rcases hx with ⟨y, hy, hxy⟩
    rw [← hxy]
    exact χ.map_source (hχsource y hy)
  have hgx_eq (x : M) (hx : x ∈ C₁) :
      g x = modifiedNormalForm hk c ε δ (χ.symm x) := by
    rcases hx with ⟨y, hy, hxy⟩
    dsimp [g, morseModifiedFunction]
    rw [← hxy, ite_eq_left (χ.map_source (hχsource y hy)), χ.left_inv (hχsource y hy)]
    rw [ite_eq_left (by simpa [ball] using hy)]
  have hnormBoundary : ∀ x : M, x ∈ {x : M | g x ≤ c - ε} → x ∈ C₁ →
      x ∉ χ '' {y : MorseModel n | morseNorm n y < R} →
      morseNormalForm hk c (χ.symm x) ≤ c - ε := by
    intro x hxA hxC hxbound
    rcases hxC with ⟨y, hy, hxy⟩
    have hyR : morseNorm n y = R := by
      by_contra hne
      have hlt : morseNorm n y < R := lt_of_le_of_ne hy hne
      apply hxbound
      exact ⟨y, hlt, hxy⟩
    have hsymm : χ.symm x = y := by
      rw [← hxy]
      exact χ.left_inv (hχsource y hy)
    have hmod : modifiedNormalForm hk c ε δ y ≤ c - ε := by
      have hgx : g x = modifiedNormalForm hk c ε δ y := by
        rw [← hsymm]
        exact hgx_eq x ⟨y, hy, hxy⟩
      rw [← hgx]
      exact hxA
    by_contra hf
    have hmu : modMu ε (‖negPart hk y‖ ^ 2) * modGamma δ ‖posPart hk y‖ ≠ 0 := by
      intro h0
      have hmod' : modifiedNormalForm hk c ε δ y = morseNormalForm hk c y :=
        modifiedNormalForm_eq_of_modulation_zero hk c ε δ h0
      have : morseNormalForm hk c y ≤ c - ε := by
        rw [← hmod']
        exact hmod
      exact hf (by simpa [hsymm] using this)
    have hnorm_le : morseNorm n y ^ 2 ≤ 4 * ε + 9 * δ ^ 2 / 4 := by
      by_contra hnot
      have hgt : 4 * ε + 9 * δ ^ 2 / 4 < morseNorm n y ^ 2 := lt_of_not_ge hnot
      exact hmu (modMu_mul_modGamma_eq_zero_of_norm_gt hk ε δ hε hδ hgt)
    have hcontra : morseNorm n y ^ 2 < R ^ 2 := lt_of_le_of_lt hnorm_le hR
    have hsqR : morseNorm n y ^ 2 = R ^ 2 := by rw [hyR]
    exact (not_lt_of_ge (le_of_eq hsqR.symm)) hcontra
  have hfix_boundary : ∀ x : M, x ∈ {x : M | g x ≤ c - ε} → x ∈ C₁ →
      x ∉ χ '' {y : MorseModel n | morseNorm n y < R} →
      modifiedCollarRetraction hk c ε (χ.symm x) = χ.symm x := by
    intro x hxA hxC hxbound
    dsimp [modifiedCollarRetraction]
    rw [ite_eq_left (hnormBoundary x hxA hxC hxbound)]
  have hretrOn : ContinuousOn (fun x : M => modifiedCollarRetraction hk c ε (χ.symm x)) S₁ := by
    have hχsymm : ContinuousOn χ.symm S₁ := χ.continuousOn_invFun.mono (by
      intro x hx
      exact hC₁target hx.2)
    have hmap : Set.MapsTo χ.symm S₁
        {y : MorseModel n | modifiedNormalForm hk c ε δ y ≤ c - ε} := by
      intro x hx
      change modifiedNormalForm hk c ε δ (χ.symm x) ≤ c - ε
      rw [← hgx_eq x hx.2]
      exact hx.1
    simpa [Function.comp_def] using
      ((continuousOn_modifiedCollarRetraction_sublevel hk c ε δ).comp hχsymm hmap)
  have hretrImage : Set.MapsTo (fun x : M => modifiedCollarRetraction hk c ε (χ.symm x)) S₁ χ.source := by
    intro x hx
    have hy : morseNorm n (χ.symm x) ≤ R := by
      rcases hx.2 with ⟨y, hy, hxy⟩
      have hsymm : χ.symm x = y := by
        rw [← hxy]
        exact χ.left_inv (hχsource y hy)
      rw [hsymm]
      exact hy
    have hle := morseNorm_modifiedCollarHomotopy_le hk c ε (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 1) (χ.symm x)
    have h1 : modifiedCollarHomotopy hk c ε 1 (χ.symm x) = modifiedCollarRetraction hk c ε (χ.symm x) :=
      modifiedCollarHomotopy_one hk c ε (χ.symm x)
    exact hχsource (modifiedCollarRetraction hk c ε (χ.symm x)) (by
      simpa [h1] using (le_trans hle hy))
  have hretrOn' : ContinuousOn (fun x : M => χ (modifiedCollarRetraction hk c ε (χ.symm x))) S₁ := by
    have hχsource' : ContinuousOn χ ((fun x : M => modifiedCollarRetraction hk c ε (χ.symm x)) '' S₁) :=
      χ.continuousOn_toFun.mono (by
        intro z hz
        rcases hz with ⟨x, hx, hxz⟩
        rw [← hxz]
        exact hretrImage hx)
    exact ContinuousOn.comp' hχsource' hretrOn (Set.mapsTo_image
      (fun x : M => modifiedCollarRetraction hk c ε (χ.symm x)) S₁)
  have hcontS₁ : ContinuousOn (morseModifiedRetraction (M := M) hk c ε R χ) S₁ := by
    have hEq : Set.EqOn (fun x : M => χ (modifiedCollarRetraction hk c ε (χ.symm x)))
        (morseModifiedRetraction (M := M) hk c ε R χ) S₁ := by
      intro x hx
      dsimp [morseModifiedRetraction]
      rw [ite_eq_left hx.2]
    exact ContinuousOn.congr hretrOn' hEq.symm
  have hcontS₂ : ContinuousOn (morseModifiedRetraction (M := M) hk c ε R χ) S₂ := by
    have hEq : Set.EqOn (fun x : M => x)
        (morseModifiedRetraction (M := M) hk c ε R χ) S₂ := by
      intro x hx
      dsimp [morseModifiedRetraction]
      by_cases hxC : x ∈ C₁
      · rw [ite_eq_left hxC]
        have hfix := hfix_boundary x hx.1 hxC (by
          intro hmem
          exact hx.2 hmem)
        have hsymm : χ (χ.symm x) = x := by
          exact χ.right_inv (hC₁target hxC)
        rw [hfix]
        exact hsymm.symm
      · rw [ite_eq_right hxC]
    exact ContinuousOn.congr continuousOn_id hEq.symm
  have hcover : S₁ ∪ S₂ = {x : M | g x ≤ c - ε} := by
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · exact hx.1
      · exact hx.1
    · intro hx
      by_cases hxC : x ∈ C₁
      · by_cases hxint : x ∈ χ '' {y : MorseModel n | morseNorm n y < R}
        · exact Or.inl ⟨hx, hxC⟩
        · exact Or.inr ⟨hx, hxint⟩
      · exact Or.inr ⟨hx, by intro hmem; exact hxC (by
          rcases hmem with ⟨y, hy, hxy⟩
          exact ⟨y, (by simpa [ball] using (le_of_lt hy)), hxy⟩)⟩
  have hcont : ContinuousOn (morseModifiedRetraction (M := M) hk c ε R χ)
      (S₁ ∪ S₂) :=
    ContinuousOn.union_of_isClosed hcontS₁ hcontS₂ hS₁closed hS₂closed
  change ContinuousOn (morseModifiedRetraction (M := M) hk c ε R χ)
    {x : M | g x ≤ c - ε}
  rwa [← hcover]

theorem continuousOn_morseModifiedRetractionHomotopy {n k : ℕ} (hk : k ≤ n) (c ε δ R : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hR : 4 * ε + 9 * δ ^ 2 / 4 < R ^ 2)
    {M : Type} [TopologicalSpace M] [T2Space M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hg : Continuous (morseModifiedFunction (M := M) hk c ε δ R χ f))
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source) :
    ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × M =>
      morseModifiedRetractionHomotopy (M := M) hk c ε R χ (1 - (p.1 : ℝ)) p.2)
      ((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ
        {x : M | morseModifiedFunction (M := M) hk c ε δ R χ f x ≤ c - ε}) := by
  let g : M → ℝ := morseModifiedFunction (M := M) hk c ε δ R χ f
  let ball : Set (MorseModel n) := {y : MorseModel n | morseNorm n y ≤ R}
  let C₁ : Set M := χ '' ball
  let S₁ : Set M := {x : M | g x ≤ c - ε} ∩ C₁
  let S₂ : Set M := {x : M | g x ≤ c - ε} ∩ {x : M | x ∉ χ '' {y : MorseModel n | morseNorm n y < R}}
  let P₁ : Set (Set.Icc (0 : ℝ) 1 × M) := Set.univ ×ˢ S₁
  let P₂ : Set (Set.Icc (0 : ℝ) 1 × M) := Set.univ ×ˢ S₂
  have hC₁closed : IsClosed C₁ := by
    simpa [C₁, ball] using isClosed_chartBallImage (M := M) χ R hχsource
  have hIntOpen : IsOpen (χ '' {y : MorseModel n | morseNorm n y < R}) := by
    have hcont : Continuous (fun y : MorseModel n => morseNorm n y) := by
      exact (continuous_norm.comp
        (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ))).congr
          (fun _ => rfl)
    exact χ.isOpen_image_of_subset_source (isOpen_lt hcont continuous_const)
      (by intro y hy; exact hχsource y (le_of_lt hy))
  have hS₁closed : IsClosed S₁ := by
    dsimp [S₁]
    exact IsClosed.inter (isClosed_le hg continuous_const) hC₁closed
  have hS₂closed : IsClosed S₂ := by
    dsimp [S₂]
    exact IsClosed.inter (isClosed_le hg continuous_const) (isClosed_compl_iff.mpr hIntOpen)
  have hP₁closed : IsClosed P₁ := isClosed_univ.prod hS₁closed
  have hP₂closed : IsClosed P₂ := isClosed_univ.prod hS₂closed
  have hC₁target : C₁ ⊆ χ.target := by
    intro x hx
    rcases hx with ⟨y, hy, hxy⟩
    rw [← hxy]
    exact χ.map_source (hχsource y hy)
  have hgx_eq (x : M) (hx : x ∈ C₁) :
      g x = modifiedNormalForm hk c ε δ (χ.symm x) := by
    rcases hx with ⟨y, hy, hxy⟩
    dsimp [g, morseModifiedFunction]
    rw [← hxy, ite_eq_left (χ.map_source (hχsource y hy)), χ.left_inv (hχsource y hy)]
    rw [ite_eq_left (by simpa [ball] using hy)]
  have hnormBoundary : ∀ x : M, x ∈ {x : M | g x ≤ c - ε} → x ∈ C₁ →
      x ∉ χ '' {y : MorseModel n | morseNorm n y < R} →
      morseNormalForm hk c (χ.symm x) ≤ c - ε := by
    intro x hxA hxC hxbound
    rcases hxC with ⟨y, hy, hxy⟩
    have hyR : morseNorm n y = R := by
      by_contra hne
      have hlt : morseNorm n y < R := lt_of_le_of_ne hy hne
      apply hxbound
      exact ⟨y, hlt, hxy⟩
    have hsymm : χ.symm x = y := by
      rw [← hxy]
      exact χ.left_inv (hχsource y hy)
    have hmod : modifiedNormalForm hk c ε δ y ≤ c - ε := by
      have hgx : g x = modifiedNormalForm hk c ε δ y := by
        rw [← hsymm]
        exact hgx_eq x ⟨y, hy, hxy⟩
      rw [← hgx]
      exact hxA
    by_contra hf
    have hmu : modMu ε (‖negPart hk y‖ ^ 2) * modGamma δ ‖posPart hk y‖ ≠ 0 := by
      intro h0
      have hmod' : modifiedNormalForm hk c ε δ y = morseNormalForm hk c y :=
        modifiedNormalForm_eq_of_modulation_zero hk c ε δ h0
      have : morseNormalForm hk c y ≤ c - ε := by
        rw [← hmod']
        exact hmod
      exact hf (by simpa [hsymm] using this)
    have hnorm_le : morseNorm n y ^ 2 ≤ 4 * ε + 9 * δ ^ 2 / 4 := by
      by_contra hnot
      have hgt : 4 * ε + 9 * δ ^ 2 / 4 < morseNorm n y ^ 2 := lt_of_not_ge hnot
      exact hmu (modMu_mul_modGamma_eq_zero_of_norm_gt hk ε δ hε hδ hgt)
    have hcontra : morseNorm n y ^ 2 < R ^ 2 := lt_of_le_of_lt hnorm_le hR
    have hsqR : morseNorm n y ^ 2 = R ^ 2 := by rw [hyR]
    exact (not_lt_of_ge (le_of_eq hsqR.symm)) hcontra
  have hfix_homotopy : ∀ x : M, x ∈ {x : M | g x ≤ c - ε} → x ∈ C₁ →
      x ∉ χ '' {y : MorseModel n | morseNorm n y < R} → ∀ t : ℝ,
      modifiedCollarHomotopy hk c ε t (χ.symm x) = χ.symm x := by
    intro x hxA hxC hxbound t
    dsimp [modifiedCollarHomotopy]
    rw [ite_eq_left (hnormBoundary x hxA hxC hxbound)]
  have hχsymmOnP₁ : ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × M => χ.symm p.2) P₁ := by
    have hmap : Set.MapsTo (fun p : Set.Icc (0 : ℝ) 1 × M => p.2) P₁ χ.target := by
      intro p hp
      exact hC₁target hp.2.2
    have hproj : ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × M => p.2) P₁ :=
      (continuous_snd.continuousOn : ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × M => p.2)
        (Set.univ : Set (Set.Icc (0 : ℝ) 1 × M))).mono (by intro p hp; trivial)
    exact ContinuousOn.comp' χ.continuousOn_invFun hproj hmap
  have hreparam : Continuous (fun p : Set.Icc (0 : ℝ) 1 × M =>
      (⟨1 - (p.1 : ℝ), by linarith [p.1.2.2], by linarith [p.1.2.1]⟩ : Set.Icc (0 : ℝ) 1)) := by
    exact Continuous.subtype_mk
      (f := fun p : Set.Icc (0 : ℝ) 1 × M => 1 - (p.1 : ℝ))
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
      (by intro p; exact ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩)
  have hstep : ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × M =>
      modifiedCollarHomotopy hk c ε (1 - (p.1 : ℝ)) (χ.symm p.2)) P₁ := by
    let reparamFun : Set.Icc (0 : ℝ) 1 × M → Set.Icc (0 : ℝ) 1 := fun p =>
      ⟨1 - (p.1 : ℝ), by linarith [p.1.2.2], by linarith [p.1.2.1]⟩
    have hpair : ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × M =>
        (reparamFun p, χ.symm p.2)) P₁ :=
      hreparam.continuousOn.prodMk hχsymmOnP₁
    have hmap : Set.MapsTo (fun p : Set.Icc (0 : ℝ) 1 × M =>
        (reparamFun p, χ.symm p.2)) P₁
        ((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ
          {y : MorseModel n | modifiedNormalForm hk c ε δ y ≤ c - ε}) := by
      intro p hp
      have hg : modifiedNormalForm hk c ε δ (χ.symm p.2) ≤ c - ε := by
        rw [← hgx_eq p.2 hp.2.2]
        exact hp.2.1
      exact ⟨trivial, hg⟩
    simpa [Function.comp_def] using
      ((continuousOn_modifiedCollarHomotopy_sublevel hk c ε δ).comp hpair hmap)
  have hstepImage : Set.MapsTo (fun p : Set.Icc (0 : ℝ) 1 × M =>
      modifiedCollarHomotopy hk c ε (1 - (p.1 : ℝ)) (χ.symm p.2)) P₁ χ.source := by
    intro p hp
    have ht0 : 0 ≤ 1 - (p.1 : ℝ) := by linarith [p.1.2.2]
    have ht1 : 1 - (p.1 : ℝ) ≤ 1 := by linarith [p.1.2.1]
    have hy : morseNorm n (χ.symm p.2) ≤ R := by
      rcases hp.2.2 with ⟨y, hy, hxy⟩
      have hsymm : χ.symm p.2 = y := by
        rw [← hxy]
        exact χ.left_inv (hχsource y hy)
      rw [hsymm]
      exact hy
    have hle := morseNorm_modifiedCollarHomotopy_le hk c ε ht0 ht1 (χ.symm p.2)
    exact hχsource (modifiedCollarHomotopy hk c ε (1 - (p.1 : ℝ)) (χ.symm p.2)) (le_trans hle hy)
  have hstep' : ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × M =>
      χ (modifiedCollarHomotopy hk c ε (1 - (p.1 : ℝ)) (χ.symm p.2))) P₁ := by
    have hχ' : ContinuousOn χ ((fun p : Set.Icc (0 : ℝ) 1 × M =>
        modifiedCollarHomotopy hk c ε (1 - (p.1 : ℝ)) (χ.symm p.2)) '' P₁) :=
      χ.continuousOn_toFun.mono (by
        intro z hz
        rcases hz with ⟨p, hp, hpz⟩
        rw [← hpz]
        exact hstepImage hp)
    exact ContinuousOn.comp' hχ' hstep (Set.mapsTo_image
      (fun p : Set.Icc (0 : ℝ) 1 × M =>
        modifiedCollarHomotopy hk c ε (1 - (p.1 : ℝ)) (χ.symm p.2)) P₁)
  have hcontP₁ : ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × M =>
      morseModifiedRetractionHomotopy (M := M) hk c ε R χ (1 - (p.1 : ℝ)) p.2) P₁ := by
    have hEq : Set.EqOn (fun p : Set.Icc (0 : ℝ) 1 × M =>
        χ (modifiedCollarHomotopy hk c ε (1 - (p.1 : ℝ)) (χ.symm p.2)))
        (fun p : Set.Icc (0 : ℝ) 1 × M =>
          morseModifiedRetractionHomotopy (M := M) hk c ε R χ (1 - (p.1 : ℝ)) p.2) P₁ := by
      intro p hp
      dsimp [morseModifiedRetractionHomotopy]
      rw [ite_eq_left hp.2.2]
    exact ContinuousOn.congr hstep' hEq.symm
  have hcontP₂ : ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × M =>
      morseModifiedRetractionHomotopy (M := M) hk c ε R χ (1 - (p.1 : ℝ)) p.2) P₂ := by
    have hEq : Set.EqOn (fun p : Set.Icc (0 : ℝ) 1 × M => p.2)
        (fun p : Set.Icc (0 : ℝ) 1 × M =>
          morseModifiedRetractionHomotopy (M := M) hk c ε R χ (1 - (p.1 : ℝ)) p.2) P₂ := by
      intro p hp
      dsimp [morseModifiedRetractionHomotopy]
      by_cases hC : p.2 ∈ C₁
      · rw [ite_eq_left hC]
        have hfix := hfix_homotopy p.2 hp.2.1 hC (by intro hmem; exact hp.2.2 hmem)
          (1 - (p.1 : ℝ))
        have hsymm : χ (χ.symm p.2) = p.2 := χ.right_inv (hC₁target hC)
        rw [hfix]
        exact hsymm.symm
      · rw [ite_eq_right hC]
    have hproj : ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × M => p.2) P₂ :=
      (continuous_snd.continuousOn : ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × M => p.2)
        (Set.univ : Set (Set.Icc (0 : ℝ) 1 × M))).mono (by intro p hp; trivial)
    exact ContinuousOn.congr hproj hEq.symm
  have hcover : P₁ ∪ P₂ = Set.univ ×ˢ {x : M | g x ≤ c - ε} := by
    ext p
    constructor
    · intro hp
      rcases hp with hp | hp
      · exact ⟨trivial, hp.2.1⟩
      · exact ⟨trivial, hp.2.1⟩
    · intro hp
      by_cases hC : p.2 ∈ C₁
      · by_cases hint : p.2 ∈ χ '' {y : MorseModel n | morseNorm n y < R}
        · exact Or.inl ⟨trivial, ⟨hp.2, hC⟩⟩
        · exact Or.inr ⟨trivial, ⟨hp.2, hint⟩⟩
      · exact Or.inr ⟨trivial, ⟨hp.2, by intro hmem; exact hC (by
          rcases hmem with ⟨y, hy, hxy⟩
          exact ⟨y, (by simpa [ball] using (le_of_lt hy)), hxy⟩)⟩⟩
  have hcont : ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × M =>
      morseModifiedRetractionHomotopy (M := M) hk c ε R χ (1 - (p.1 : ℝ)) p.2)
      (P₁ ∪ P₂) :=
    ContinuousOn.union_of_isClosed hcontP₁ hcontP₂ hP₁closed hP₂closed
  change ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × M =>
      morseModifiedRetractionHomotopy (M := M) hk c ε R χ (1 - (p.1 : ℝ)) p.2)
      (Set.univ ×ˢ {x : M | g x ≤ c - ε})
  rwa [← hcover]

theorem morseModifiedRetractionHomotopy_zero {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source) (x : M) :
    morseModifiedRetractionHomotopy (M := M) hk c ε R χ 0 x = x := by
  by_cases hC : x ∈ χ '' {y : MorseModel n | morseNorm n y ≤ R}
  · dsimp [morseModifiedRetractionHomotopy]
    rw [ite_eq_left hC]
    have hxt : x ∈ χ.target := by
      rcases hC with ⟨y, hy, hxy⟩
      rw [← hxy]
      exact χ.map_source (hχsource y hy)
    rw [modifiedCollarHomotopy_zero]
    exact χ.right_inv hxt
  · dsimp [morseModifiedRetractionHomotopy]
    rw [ite_eq_right hC]

theorem morseModifiedRetractionHomotopy_one {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (x : M) :
    morseModifiedRetractionHomotopy (M := M) hk c ε R χ 1 x =
      morseModifiedRetraction (M := M) hk c ε R χ x := by
  by_cases hC : x ∈ χ '' {y : MorseModel n | morseNorm n y ≤ R}
  · dsimp [morseModifiedRetractionHomotopy, morseModifiedRetraction]
    rw [ite_eq_left hC, ite_eq_left hC]
    rw [modifiedCollarHomotopy_one]
  · dsimp [morseModifiedRetractionHomotopy, morseModifiedRetraction]
    rw [ite_eq_right hC, ite_eq_right hC]

theorem morseModifiedRetraction_mem_lowerUnion {n k : ℕ} (hk : k ≤ n) (c ε δ R : ℝ)
    (hε : 0 < ε)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source)
    {x : M} (hx : morseModifiedFunction (M := M) hk c ε δ R χ f x ≤ c - ε) :
    morseModifiedRetraction (M := M) hk c ε R χ x ∈
      sublevel f (c - ε) ∪ χ '' (Set.range (fun z : ClosedCell k =>
        cellMap (Real.sqrt (2 * ε)) (z : EuclideanSpace ℝ (Fin k)))) := by
  let g : M → ℝ := morseModifiedFunction (M := M) hk c ε δ R χ f
  let ball : Set (MorseModel n) := {y : MorseModel n | morseNorm n y ≤ R}
  change g x ≤ c - ε at hx
  by_cases hC : x ∈ χ '' ball
  · rcases hC with ⟨y, hy, hxy⟩
    have hsymm : χ.symm x = y := by
      rw [← hxy]
      exact χ.left_inv (hχsource y hy)
    have hmod : modifiedNormalForm hk c ε δ y ≤ c - ε := by
      have hgx : g x = modifiedNormalForm hk c ε δ y := by
        rw [← hsymm]
        dsimp [g, morseModifiedFunction]
        rw [← hxy, ite_eq_left (χ.map_source (hχsource y hy)), χ.left_inv (hχsource y hy)]
        rw [ite_eq_left (by simpa [ball] using hy)]
      rw [← hgx]
      exact hx
    have hzmem := modifiedCollarRetraction_mem_lowerCellUnion hk c ε hε y
    have hleNorm : morseNorm n (modifiedCollarRetraction hk c ε y) ≤ morseNorm n y := by
      have h1 := morseNorm_modifiedCollarHomotopy_le hk c ε (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (1 : ℝ) ≤ 1) y
      simpa [modifiedCollarHomotopy_one hk c ε y] using h1
    have hleR : morseNorm n (modifiedCollarRetraction hk c ε y) ≤ R := le_trans hleNorm hy
    dsimp [morseModifiedRetraction]
    rw [hsymm]
    rw [ite_eq_left ⟨y, hy, hxy⟩]
    rcases hzmem with hzlow | hzcell
    · have hfz : f (χ (modifiedCollarRetraction hk c ε y)) ≤ c - ε := by
        rw [hnorm (modifiedCollarRetraction hk c ε y) hleR]
        exact hzlow
      exact Or.inl hfz
    · rcases hzcell with ⟨u, hu⟩
      exact Or.inr ⟨modifiedCollarRetraction hk c ε y, ⟨u, hu⟩, rfl⟩
  · dsimp [morseModifiedRetraction]
    rw [ite_eq_right hC]
    have hgx : g x = f x := by
      dsimp [g, morseModifiedFunction]
      by_cases hxt : x ∈ χ.target
      · rw [ite_eq_left hxt]
        have hle' : ¬ morseNorm n (χ.symm x) ≤ R := by
          intro hle
          apply hC
          exact ⟨χ.symm x, hle, χ.right_inv hxt⟩
        rw [ite_eq_right hle']
      · rw [ite_eq_right hxt]
    exact Or.inl (by
      change f x ≤ c - ε
      rw [← hgx]
      exact hx)

theorem morseModifiedRetractionHomotopy_mem_sublevel {n k : ℕ} (hk : k ≤ n) (c ε δ R : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x : M}
    (hx : morseModifiedFunction (M := M) hk c ε δ R χ f x ≤ c - ε) :
    morseModifiedFunction (M := M) hk c ε δ R χ f
      (morseModifiedRetractionHomotopy (M := M) hk c ε R χ t x) ≤ c - ε := by
  let g : M → ℝ := morseModifiedFunction (M := M) hk c ε δ R χ f
  let ball : Set (MorseModel n) := {y : MorseModel n | morseNorm n y ≤ R}
  change g x ≤ c - ε at hx
  by_cases hC : x ∈ χ '' ball
  · rcases hC with ⟨y, hy, hxy⟩
    have hsymm : χ.symm x = y := by
      rw [← hxy]
      exact χ.left_inv (hχsource y hy)
    have hmod : modifiedNormalForm hk c ε δ y ≤ c - ε := by
      have hgx : g x = modifiedNormalForm hk c ε δ y := by
        rw [← hsymm]
        dsimp [g, morseModifiedFunction]
        rw [← hxy, ite_eq_left (χ.map_source (hχsource y hy)), χ.left_inv (hχsource y hy)]
        rw [ite_eq_left (by simpa [ball] using hy)]
      rw [← hgx]
      exact hx
    have hnormLe : morseNorm n (modifiedCollarHomotopy hk c ε t y) ≤ R :=
      le_trans (morseNorm_modifiedCollarHomotopy_le hk c ε ht0 ht1 y) hy
    have hval : morseModifiedFunction (M := M) hk c ε δ R χ f
        (morseModifiedRetractionHomotopy (M := M) hk c ε R χ t x) =
        modifiedNormalForm hk c ε δ (modifiedCollarHomotopy hk c ε t y) := by
      have hzsrc : modifiedCollarHomotopy hk c ε t y ∈ χ.source :=
        hχsource (modifiedCollarHomotopy hk c ε t y) hnormLe
      dsimp [morseModifiedRetractionHomotopy]
      rw [ite_eq_left ⟨y, hy, hxy⟩]
      rw [hsymm]
      dsimp [morseModifiedFunction]
      rw [ite_eq_left (χ.map_source hzsrc)]
      rw [χ.left_inv hzsrc]
      rw [ite_eq_left (by simpa [ball] using hnormLe)]
    rw [hval]
    exact modifiedCollarHomotopy_mem_sublevel hk c ε δ hε hδ ht0 ht1 hmod
  · dsimp [morseModifiedRetractionHomotopy]
    rw [ite_eq_right hC]
    exact hx

theorem lowerUnionCellImage_subset_modifiedSublevel {n k : ℕ} (hk : k ≤ n) (c ε δ R : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hεR : Real.sqrt (2 * ε) ≤ R)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source) :
    {x : M | x ∈ sublevel f (c - ε) ∪ χ '' (Set.range (fun z : ClosedCell k =>
      cellMap (Real.sqrt (2 * ε)) (z : EuclideanSpace ℝ (Fin k))))} ⊆
    {x : M | morseModifiedFunction (M := M) hk c ε δ R χ f x ≤ c - ε} := by
  let g : M → ℝ := morseModifiedFunction (M := M) hk c ε δ R χ f
  intro x hx
  change g x ≤ c - ε
  rcases hx with hflow | hcell
  · have hle : g x ≤ f x := morseModifiedFunction_le_f (M := M) hk c ε δ R hε χ f hnorm x
    exact le_trans hle hflow
  · rcases hcell with ⟨y, hy, hxy⟩
    rcases hy with ⟨u, hu⟩
    have hyb : morseNorm n y ≤ R := by
      rw [← hu]
      exact norm_cellMap_le hk ε R hεR (u : EuclideanSpace ℝ (Fin k)) u.2
    have hysrc : y ∈ χ.source := hχsource y hyb
    have hgx : g x = modifiedNormalForm hk c ε δ y := by
      dsimp [g, morseModifiedFunction]
      rw [← hxy, ite_eq_left (χ.map_source hysrc), χ.left_inv hysrc, ite_eq_left hyb]
    rw [hgx]
    rw [← hu]
    exact modifiedNormalForm_cell_mem_lower hk c ε δ hε hδ u

theorem modifiedSublevel_subset_lower_union_modelHandle {n k : ℕ} (hk : k ≤ n)
    (c ε δ r : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hr : 3 * δ / 2 ≤ r) :
    {y : MorseModel n | modifiedNormalForm hk c ε δ y ≤ c - ε} ⊆
      {y : MorseModel n | morseNormalForm hk c y ≤ c - ε} ∪ modelHandle hk ε r := by
  intro y hy
  change modifiedNormalForm hk c ε δ y ≤ c - ε at hy
  by_cases hf : morseNormalForm hk c y ≤ c - ε
  · exact Or.inl hf
  · have hgt : c - ε < morseNormalForm hk c y := lt_of_not_ge hf
    have hsplit := morseNormalForm_split hk c y
    have hneg_le : ‖negPart hk y‖ ^ 2 ≤ ‖posPart hk y‖ ^ 2 + 2 * ε := by
      nlinarith only [hsplit, hgt]
    have hdip : 0 < modMu ε (‖negPart hk y‖ ^ 2) * modGamma δ ‖posPart hk y‖ := by
      have hsplitM := modifiedNormalForm_split hk c ε δ y
      have hnonneg : 0 ≤ modMu ε (‖negPart hk y‖ ^ 2) * modGamma δ ‖posPart hk y‖ := by
        exact mul_nonneg (modMu_nonneg (le_of_lt hε)) (modGamma_nonneg δ ‖posPart hk y‖)
      have hdip' : modMu ε (‖negPart hk y‖ ^ 2) * modGamma δ ‖posPart hk y‖ ≥
          morseNormalForm hk c y - (c - ε) := by
        nlinarith only [hy, hsplitM, hsplit]
      nlinarith only [hnonneg, hdip', hgt]
    have hmu_pos : 0 < modMu ε (‖negPart hk y‖ ^ 2) := by
      have hg_nonneg : 0 ≤ modGamma δ ‖posPart hk y‖ := modGamma_nonneg δ ‖posPart hk y‖
      have hg_pos : 0 < modGamma δ ‖posPart hk y‖ := by
        by_contra hg0
        have hg0' : modGamma δ ‖posPart hk y‖ = 0 := le_antisymm (not_lt.mp hg0) hg_nonneg
        rw [hg0', mul_zero] at hdip
        linarith
      have hmu_nonneg : 0 ≤ modMu ε (‖negPart hk y‖ ^ 2) := modMu_nonneg (le_of_lt hε)
      by_contra hmu0
      have hmu0' : modMu ε (‖negPart hk y‖ ^ 2) = 0 := le_antisymm (not_lt.mp hmu0) hmu_nonneg
      rw [hmu0', zero_mul] at hdip
      linarith
    have hg_pos : 0 < modGamma δ ‖posPart hk y‖ := by
      have hg_nonneg : 0 ≤ modGamma δ ‖posPart hk y‖ := modGamma_nonneg δ ‖posPart hk y‖
      by_contra hg0
      have hg0' : modGamma δ ‖posPart hk y‖ = 0 := le_antisymm (not_lt.mp hg0) hg_nonneg
      rw [hg0', mul_zero] at hdip
      linarith
    have hneg_lt : ‖negPart hk y‖ ^ 2 < 4 * ε := by
      by_contra hnot
      have hle : 4 * ε ≤ ‖negPart hk y‖ ^ 2 := le_of_not_gt hnot
      have hz := modMu_zero hε hle
      rw [hz] at hmu_pos
      linarith
    have hpos_lt : ‖posPart hk y‖ < 3 * δ / 2 := by
      by_contra hnot
      have hle : 3 * δ / 2 ≤ ‖posPart hk y‖ := le_of_not_gt hnot
      have hz := modGamma_zero hδ hle
      rw [hz] at hg_pos
      linarith
    have hpos_norm : 0 ≤ ‖posPart hk y‖ := norm_nonneg _
    have hpos_le : ‖posPart hk y‖ ^ 2 ≤ r ^ 2 := by
      nlinarith only [hpos_lt, hr, hpos_norm]
    exact Or.inr (by
      dsimp [modelHandle]
      constructor
      · exact hpos_le
      · exact hneg_le)

theorem modifiedSublevel_union_modelHandle_eq {n k : ℕ} (hk : k ≤ n) (c ε δ r : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hr : 3 * δ / 2 ≤ r) :
    {y : MorseModel n | modifiedNormalForm hk c ε δ y ≤ c - ε} ∪ modelHandle hk ε r =
      {y : MorseModel n | morseNormalForm hk c y ≤ c - ε} ∪ modelHandle hk ε r := by
  ext y
  constructor
  · intro hy
    rcases hy with hmod | hh
    · by_cases hf : morseNormalForm hk c y ≤ c - ε
      · exact Or.inl hf
      · exact (modifiedSublevel_subset_lower_union_modelHandle hk c ε δ r hε hδ hr (by
          exact hmod))
    · exact Or.inr hh
  · intro hy
    rcases hy with hf | hh
    · exact Or.inl (le_trans (modifiedNormalForm_le_f hk c ε δ hε y) hf)
    · exact Or.inr hh

theorem modifiedNormalForm_eq_of_norm_large {n k : ℕ} (hk : k ≤ n) (c ε δ r : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hr : r ^ 2 ≥ ε + 9 * δ ^ 2 / 8) (y : MorseModel n)
    (hy : 2 * ε + 2 * r ^ 2 ≤ morseNorm n y ^ 2) :
    modifiedNormalForm hk c ε δ y = morseNormalForm hk c y := by
  have hsplit := modifiedNormalForm_split hk c ε δ y
  rw [hsplit, morseNormalForm_split]
  have hnorm : morseNorm n y ^ 2 = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 := by
    simpa [add_comm] using (morseNorm_sq_eq_negPart_add_posPart hk y)
  by_cases hpos : 3 * δ / 2 ≤ ‖posPart hk y‖
  · have hg : modGamma δ ‖posPart hk y‖ = 0 := modGamma_zero hδ hpos
    simp [hg]
  · have hpos_lt : ‖posPart hk y‖ < 3 * δ / 2 := lt_of_not_ge hpos
    have hpos_lt_sq : ‖posPart hk y‖ ^ 2 ≤ (3 * δ / 2) ^ 2 := by
      have hlt : ‖posPart hk y‖ ^ 2 < (3 * δ / 2) ^ 2 := by
        rw [sq_lt_sq]
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity : 0 ≤ 3 * δ / 2)]
        exact hpos_lt
      exact le_of_lt hlt
    have hB : (3 * δ / 2) ^ 2 = 9 * δ ^ 2 / 4 := by ring
    have hpos_lt_sq' : ‖posPart hk y‖ ^ 2 ≤ 9 * δ ^ 2 / 4 := by
      rw [hB] at hpos_lt_sq
      exact hpos_lt_sq
    have hle : 2 * ε + 2 * r ^ 2 ≤ ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 := by
      rw [hnorm] at hy
      exact hy
    have hneg : 4 * ε ≤ ‖negPart hk y‖ ^ 2 := by
      have h1 : 2 * ε + 2 * r ^ 2 - 9 * δ ^ 2 / 4 ≤ ‖negPart hk y‖ ^ 2 := by
        nlinarith only [hle, hpos_lt_sq']
      have h2 : 4 * ε ≤ 2 * ε + 2 * r ^ 2 - 9 * δ ^ 2 / 4 := by
        have h4 : 2 * r ^ 2 ≥ 2 * ε + 9 * δ ^ 2 / 4 := by
          nlinarith only [hr]
        nlinarith only [h4]
      nlinarith only [h1, h2]
    have hmu : modMu ε (‖negPart hk y‖ ^ 2) = 0 := modMu_zero hε hneg
    simp [hmu]

theorem morseModifiedSublevel_union_handleImage_eq {n k : ℕ} (hk : k ≤ n) (c ε δ r R : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hr : 3 * δ / 2 ≤ r)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source) :
    {x : M | morseModifiedFunction (M := M) hk c ε δ R χ f x ≤ c - ε} ∪
        χ '' (modelHandle hk ε r : Set (MorseModel n)) =
      {x : M | f x ≤ c - ε} ∪ χ '' (modelHandle hk ε r : Set (MorseModel n)) := by
  let g : M → ℝ := morseModifiedFunction (M := M) hk c ε δ R χ f
  ext x
  constructor
  · intro hx
    rcases hx with hg | hh
    · by_cases hC : x ∈ χ '' {y : MorseModel n | morseNorm n y ≤ R}
      · rcases hC with ⟨y, hy, hxy⟩
        have hsymm : χ.symm x = y := by
          rw [← hxy]
          exact χ.left_inv (hχsource y hy)
        have hgx : g x = modifiedNormalForm hk c ε δ y := by
          dsimp [g, morseModifiedFunction]
          rw [← hxy, ite_eq_left (χ.map_source (hχsource y hy)), χ.left_inv (hχsource y hy)]
          rw [ite_eq_left (by simpa using hy)]
        have hmod : modifiedNormalForm hk c ε δ y ≤ c - ε := by
          rw [← hgx]
          exact hg
        have hmem : y ∈ {y : MorseModel n | morseNormalForm hk c y ≤ c - ε} ∪
            (modelHandle hk ε r : Set (MorseModel n)) :=
          modifiedSublevel_subset_lower_union_modelHandle hk c ε δ r hε hδ hr (by
            exact hmod)
        rcases hmem with hlow | hh
        · have hfx : f x ≤ c - ε := by
            rw [← hxy]
            rw [hnorm y hy]
            exact hlow
          exact Or.inl hfx
        · exact Or.inr (by
            rw [← hxy]
            exact ⟨y, hh, rfl⟩)
      · have hgx : g x = f x := by
          dsimp [g, morseModifiedFunction]
          by_cases hxt : x ∈ χ.target
          · rw [ite_eq_left hxt]
            have hnot : ¬ morseNorm n (χ.symm x) ≤ R := by
              intro hle
              apply hC
              exact ⟨χ.symm x, hle, χ.right_inv hxt⟩
            rw [ite_eq_right hnot]
          · rw [ite_eq_right hxt]
        exact Or.inl (by
          change f x ≤ c - ε
          rw [← hgx]
          exact hg)
    · exact Or.inr hh
  · intro hx
    rcases hx with hf | hh
    · exact Or.inl (le_trans (morseModifiedFunction_le_f (M := M) hk c ε δ R hε χ f hnorm x) hf)
    · exact Or.inr hh

theorem morseModifiedRetraction_eq_self_of_mem_lowerUnion {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ)
    (hε : 0 < ε) (hεR : Real.sqrt (2 * ε) ≤ R)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source)
    {x : M}
    (hx : x ∈ sublevel f (c - ε) ∪ χ '' (Set.range (fun z : ClosedCell k =>
      cellMap (Real.sqrt (2 * ε)) (z : EuclideanSpace ℝ (Fin k))))) :
    morseModifiedRetraction (M := M) hk c ε R χ x = x := by
  let ball : Set (MorseModel n) := {y : MorseModel n | morseNorm n y ≤ R}
  rcases hx with hflow | hcell
  · by_cases hC : x ∈ χ '' ball
    · rcases hC with ⟨y, hy, hxy⟩
      have hfy : morseNormalForm hk c y ≤ c - ε := by
        have hfx : f (χ y) ≤ c - ε := by
          change f x ≤ c - ε at hflow
          rw [hxy]
          exact hflow
        rwa [hnorm y hy] at hfx
      have hsymm : χ.symm x = y := by
        rw [← hxy]
        exact χ.left_inv (hχsource y hy)
      dsimp [morseModifiedRetraction]
      rw [ite_eq_left ⟨y, hy, hxy⟩]
      dsimp [modifiedCollarRetraction]
      rw [ite_eq_left (by simpa [hsymm] using hfy)]
      exact χ.right_inv (by
        rw [← hxy]
        exact χ.map_source (hχsource y hy))
    · dsimp [morseModifiedRetraction]
      rw [ite_eq_right hC]
  · rcases hcell with ⟨y, hy, hxy⟩
    have hyCell : y ∈ Set.range (fun z : ClosedCell k =>
        cellMap (Real.sqrt (2 * ε)) (z : EuclideanSpace ℝ (Fin k))) := hy
    rcases hy with ⟨u, hu⟩
    have hyb : morseNorm n y ≤ R := by
      rw [← hu]
      exact norm_cellMap_le hk ε R hεR (u : EuclideanSpace ℝ (Fin k)) u.2
    have hfix : modifiedCollarRetraction hk c ε y = y := by
      have h1 := modifiedCollarHomotopy_fix_cell hk c ε hε (t := 1) hyCell
      simpa [modifiedCollarHomotopy_one hk c ε y] using h1
    have hsymm : χ.symm x = y := by
      rw [← hxy]
      exact χ.left_inv (hχsource y hyb)
    dsimp [morseModifiedRetraction]
    rw [ite_eq_left ⟨y, hyb, hxy⟩]
    rw [hsymm, hfix]
    exact hxy

theorem morseModifiedRetractionHomotopy_eq_self_of_mem_lowerUnion {n k : ℕ} (hk : k ≤ n)
    (c ε R : ℝ) (hε : 0 < ε) (hεR : Real.sqrt (2 * ε) ≤ R)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source)
    {t : ℝ} {x : M}
    (hx : x ∈ sublevel f (c - ε) ∪ χ '' (Set.range (fun z : ClosedCell k =>
      cellMap (Real.sqrt (2 * ε)) (z : EuclideanSpace ℝ (Fin k))))) :
    morseModifiedRetractionHomotopy (M := M) hk c ε R χ t x = x := by
  let ball : Set (MorseModel n) := {y : MorseModel n | morseNorm n y ≤ R}
  rcases hx with hflow | hcell
  · by_cases hC : x ∈ χ '' ball
    · rcases hC with ⟨y, hy, hxy⟩
      have hfy : morseNormalForm hk c y ≤ c - ε := by
        have hfx : f (χ y) ≤ c - ε := by
          change f x ≤ c - ε at hflow
          rw [hxy]
          exact hflow
        rwa [hnorm y hy] at hfx
      have hsymm : χ.symm x = y := by
        rw [← hxy]
        exact χ.left_inv (hχsource y hy)
      dsimp [morseModifiedRetractionHomotopy]
      rw [ite_eq_left ⟨y, hy, hxy⟩]
      rw [modifiedCollarHomotopy_eq_self_of_lower hk c ε (by simpa [hsymm] using hfy)]
      exact χ.right_inv (by
        rw [← hxy]
        exact χ.map_source (hχsource y hy))
    · dsimp [morseModifiedRetractionHomotopy]
      rw [ite_eq_right hC]
  · rcases hcell with ⟨y, hy, hxy⟩
    have hyCell : y ∈ Set.range (fun z : ClosedCell k =>
        cellMap (Real.sqrt (2 * ε)) (z : EuclideanSpace ℝ (Fin k))) := hy
    rcases hy with ⟨u, hu⟩
    have hyb : morseNorm n y ≤ R := by
      rw [← hu]
      exact norm_cellMap_le hk ε R hεR (u : EuclideanSpace ℝ (Fin k)) u.2
    have hfix : modifiedCollarHomotopy hk c ε t y = y :=
      modifiedCollarHomotopy_fix_cell hk c ε hε hyCell
    have hsymm : χ.symm x = y := by
      rw [← hxy]
      exact χ.left_inv (hχsource y hyb)
    dsimp [morseModifiedRetractionHomotopy]
    rw [ite_eq_left ⟨y, hyb, hxy⟩]
    rw [hsymm, hfix]
    exact hxy

theorem modifiedCollarHomotopy_fix_handle {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    (hε : 0 < ε) {t : ℝ} {y : MorseModel n}
    (hy : y ∈ Set.range (fun p : CellBoundary k × ClosedCell (n - k) =>
      cocoreModelPoint hk ε r p)) :
    modifiedCollarHomotopy hk c ε t y = y := by
  rcases hy with ⟨p, hp⟩
  have hfy : morseNormalForm hk c y ≤ c - ε := by
    rw [← hp]
    exact le_of_eq (morseNormalForm_cocoreModelPoint hk c ε r (le_of_lt hε) p)
  dsimp [modifiedCollarHomotopy]
  rw [ite_eq_left hfy]

theorem modifiedNormalForm_cocoreModelPoint_mem_lower {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    (hε : 0 < ε) (p : CellBoundary k × ClosedCell (n - k)) :
    modifiedNormalForm hk c ε δ (cocoreModelPoint hk ε r p) ≤ c - ε := by
  rw [modifiedNormalForm_eq_sub_dip]
  have hnf : morseNormalForm hk c (cocoreModelPoint hk ε r p) = c - ε :=
    morseNormalForm_cocoreModelPoint hk c ε r (le_of_lt hε) p
  rw [hnf]
  have hd : 0 ≤ modelModifiedDip hk ε δ (cocoreModelPoint hk ε r p) :=
    modelModifiedDip_nonneg hk ε δ (le_of_lt hε) _
  linarith

theorem lowerHandleUnion_subset_modifiedSublevel {n k : ℕ} (hk : k ≤ n) (c ε r δ R : ℝ)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ R)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source) :
    {x : M | x ∈ sublevel f (c - ε) ∪ χ '' (Set.range (fun p : CellBoundary k × ClosedCell (n - k) =>
      cocoreModelPoint hk ε r p))} ⊆
    {x : M | morseModifiedFunction (M := M) hk c ε δ R χ f x ≤ c - ε} := by
  let g : M → ℝ := morseModifiedFunction (M := M) hk c ε δ R χ f
  intro x hx
  change g x ≤ c - ε
  rcases hx with hflow | hhandle
  · have hle : g x ≤ f x := morseModifiedFunction_le_f (M := M) hk c ε δ R hε χ f hnorm x
    exact le_trans hle hflow
  · rcases hhandle with ⟨y, hy, hxy⟩
    rcases hy with ⟨p, hp⟩
    have hyb : morseNorm n y ≤ R := by
      rw [← hp]
      exact le_trans (cocoreModelPoint_norm_le hk ε r (le_of_lt hε) p) hεr
    have hysrc : y ∈ χ.source := hχsource y hyb
    have hgx : g x = modifiedNormalForm hk c ε δ y := by
      dsimp [g, morseModifiedFunction]
      rw [← hxy, ite_eq_left (χ.map_source hysrc), χ.left_inv hysrc, ite_eq_left hyb]
    rw [hgx]
    rw [← hp]
    exact modifiedNormalForm_cocoreModelPoint_mem_lower hk c ε r δ hε p

theorem morseModifiedRetraction_eq_self_of_mem_lowerHandleUnion {n k : ℕ} (hk : k ≤ n)
    (c ε r R : ℝ) (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ R)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source)
    {x : M}
    (hx : x ∈ sublevel f (c - ε) ∪ χ '' (Set.range (fun p : CellBoundary k × ClosedCell (n - k) =>
      cocoreModelPoint hk ε r p))) :
    morseModifiedRetraction (M := M) hk c ε R χ x = x := by
  let ball : Set (MorseModel n) := {y : MorseModel n | morseNorm n y ≤ R}
  rcases hx with hflow | hhandle
  · by_cases hC : x ∈ χ '' ball
    · rcases hC with ⟨y, hy, hxy⟩
      have hfy : morseNormalForm hk c y ≤ c - ε := by
        have hfx : f (χ y) ≤ c - ε := by
          change f x ≤ c - ε at hflow
          rw [hxy]
          exact hflow
        rwa [hnorm y hy] at hfx
      have hsymm : χ.symm x = y := by
        rw [← hxy]
        exact χ.left_inv (hχsource y hy)
      dsimp [morseModifiedRetraction]
      rw [ite_eq_left ⟨y, hy, hxy⟩]
      dsimp [modifiedCollarRetraction]
      rw [ite_eq_left (by simpa [hsymm] using hfy)]
      exact χ.right_inv (by
        rw [← hxy]
        exact χ.map_source (hχsource y hy))
    · dsimp [morseModifiedRetraction]
      rw [ite_eq_right hC]
  · rcases hhandle with ⟨y, hy, hxy⟩
    have hyHandle : y ∈ Set.range (fun p : CellBoundary k × ClosedCell (n - k) =>
        cocoreModelPoint hk ε r p) := hy
    rcases hy with ⟨p, hp⟩
    have hyb : morseNorm n y ≤ R := by
      rw [← hp]
      exact le_trans (cocoreModelPoint_norm_le hk ε r (le_of_lt hε) p) hεr
    have hfix : modifiedCollarRetraction hk c ε y = y := by
      have h1 := modifiedCollarHomotopy_fix_handle hk c ε r hε (t := 1) hyHandle
      simpa [modifiedCollarHomotopy_one hk c ε y] using h1
    have hsymm : χ.symm x = y := by
      rw [← hxy]
      exact χ.left_inv (hχsource y hyb)
    dsimp [morseModifiedRetraction]
    rw [ite_eq_left ⟨y, hyb, hxy⟩]
    rw [hsymm, hfix]
    exact hxy

theorem morseModifiedRetractionHomotopy_eq_self_of_mem_lowerHandleUnion {n k : ℕ} (hk : k ≤ n)
    (c ε r R : ℝ) (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ R)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source)
    {t : ℝ} {x : M}
    (hx : x ∈ sublevel f (c - ε) ∪ χ '' (Set.range (fun p : CellBoundary k × ClosedCell (n - k) =>
      cocoreModelPoint hk ε r p))) :
    morseModifiedRetractionHomotopy (M := M) hk c ε R χ t x = x := by
  let ball : Set (MorseModel n) := {y : MorseModel n | morseNorm n y ≤ R}
  rcases hx with hflow | hhandle
  · by_cases hC : x ∈ χ '' ball
    · rcases hC with ⟨y, hy, hxy⟩
      have hfy : morseNormalForm hk c y ≤ c - ε := by
        have hfx : f (χ y) ≤ c - ε := by
          change f x ≤ c - ε at hflow
          rw [hxy]
          exact hflow
        rwa [hnorm y hy] at hfx
      have hsymm : χ.symm x = y := by
        rw [← hxy]
        exact χ.left_inv (hχsource y hy)
      dsimp [morseModifiedRetractionHomotopy]
      rw [ite_eq_left ⟨y, hy, hxy⟩]
      rw [modifiedCollarHomotopy_eq_self_of_lower hk c ε (by simpa [hsymm] using hfy)]
      exact χ.right_inv (by
        rw [← hxy]
        exact χ.map_source (hχsource y hy))
    · dsimp [morseModifiedRetractionHomotopy]
      rw [ite_eq_right hC]
  · rcases hhandle with ⟨y, hy, hxy⟩
    have hyb : morseNorm n y ≤ R := by
      rcases hy with ⟨p, hp⟩
      rw [← hp]
      exact le_trans (cocoreModelPoint_norm_le hk ε r (le_of_lt hε) p) hεr
    have hfix : modifiedCollarHomotopy hk c ε t y = y :=
      modifiedCollarHomotopy_fix_handle hk c ε r hε hy
    have hsymm : χ.symm x = y := by
      rw [← hxy]
      exact χ.left_inv (hχsource y hyb)
    dsimp [morseModifiedRetractionHomotopy]
    rw [ite_eq_left ⟨y, hyb, hxy⟩]
    rw [hsymm, hfix]
    exact hxy

/-! ## Relative homotopy equivalences -/

noncomputable def morseModifiedLowerSublevelHomotopyEquiv {n k : ℕ} (hk : k ≤ n) (c ε δ R : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hR : 4 * ε + 9 * δ ^ 2 / 4 < R ^ 2)
    (hεR : Real.sqrt (2 * ε) ≤ R)
    {M : Type} [TopologicalSpace M] [T2Space M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hg : Continuous (morseModifiedFunction (M := M) hk c ε δ R χ f))
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source) :
    ContinuousMap.HomotopyEquiv
      (SublevelSpace (morseModifiedFunction (M := M) hk c ε δ R χ f) (c - ε))
      {x : M // x ∈ sublevel f (c - ε) ∪ χ '' (Set.range (fun z : ClosedCell k =>
        cellMap (Real.sqrt (2 * ε)) (z : EuclideanSpace ℝ (Fin k))))} := by
  let cellRange : Set (MorseModel n) := Set.range (fun z : ClosedCell k =>
    cellMap (Real.sqrt (2 * ε)) (z : EuclideanSpace ℝ (Fin k)))
  let A : Type := SublevelSpace (morseModifiedFunction (M := M) hk c ε δ R χ f) (c - ε)
  let B : Type := {x : M // x ∈ sublevel f (c - ε) ∪ χ '' cellRange}
  have hretrCont : Continuous (fun x : SublevelSpace (morseModifiedFunction (M := M)
      hk c ε δ R χ f) (c - ε) =>
      morseModifiedRetraction (M := M) hk c ε R χ x.1) := by
    have hcont := continuousOn_morseModifiedRetraction (M := M) hk c ε δ R hε hδ hR
      χ f hg hχsource
    exact (continuousOn_iff_continuous_domRestrict).1 (by
      simpa [SublevelSpace, sublevel] using hcont)
  let toFun : C(SublevelSpace (morseModifiedFunction (M := M) hk c ε δ R χ f) (c - ε),
      {x : M // x ∈ sublevel f (c - ε) ∪ χ '' cellRange}) :=
    ContinuousMap.mk
      (fun x : SublevelSpace (morseModifiedFunction (M := M) hk c ε δ R χ f) (c - ε) =>
        ⟨morseModifiedRetraction (M := M) hk c ε R χ x.1,
          morseModifiedRetraction_mem_lowerUnion (M := M) hk c ε δ R hε χ f hnorm hχsource x.2⟩)
      (by
        exact Continuous.subtype_mk hretrCont (by
          intro x
          exact morseModifiedRetraction_mem_lowerUnion (M := M) hk c ε δ R hε χ f hnorm hχsource x.2))
  let invFun : C({x : M // x ∈ sublevel f (c - ε) ∪ χ '' cellRange},
      SublevelSpace (morseModifiedFunction (M := M) hk c ε δ R χ f) (c - ε)) :=
    ContinuousMap.mk
      (fun x : {x : M // x ∈ sublevel f (c - ε) ∪ χ '' cellRange} =>
        ⟨x.1, (lowerUnionCellImage_subset_modifiedSublevel (M := M) hk c ε δ R hε hδ hεR
          χ f hnorm hχsource) x.2⟩)
      (by
        exact Continuous.subtype_mk continuous_subtype_val (by
          intro x
          exact lowerUnionCellImage_subset_modifiedSublevel (M := M) hk c ε δ R hε hδ hεR
            χ f hnorm hχsource x.2))
  let leftHomo : ContinuousMap.Homotopy (invFun.comp toFun)
      (ContinuousMap.id (SublevelSpace (morseModifiedFunction (M := M) hk c ε δ R χ f)
        (c - ε))) :=
    { toFun := ContinuousMap.mk
        (fun p : Set.Icc (0 : ℝ) 1 × SublevelSpace (morseModifiedFunction (M := M)
            hk c ε δ R χ f) (c - ε) =>
          (⟨morseModifiedRetractionHomotopy (M := M) hk c ε R χ (1 - (p.1 : ℝ)) p.2.1,
            by
              have ht0 : 0 ≤ 1 - (p.1 : ℝ) := by exact sub_nonneg.mpr p.1.2.2
              have ht1 : 1 - (p.1 : ℝ) ≤ 1 := by
                exact sub_le_self (a := (1 : ℝ)) (b := (p.1 : ℝ)) p.1.2.1
              exact morseModifiedRetractionHomotopy_mem_sublevel (M := M) hk c ε δ R hε hδ
                χ f hχsource ht0 ht1 p.2.2⟩ :
            SublevelSpace (morseModifiedFunction (M := M) hk c ε δ R χ f) (c - ε)))
        (by
          have hcontH : Continuous (fun p : Set.Icc (0 : ℝ) 1 ×
              SublevelSpace (morseModifiedFunction (M := M) hk c ε δ R χ f) (c - ε) =>
              morseModifiedRetractionHomotopy (M := M) hk c ε R χ (1 - (p.1 : ℝ)) p.2.1) := by
            have hcont := continuousOn_morseModifiedRetractionHomotopy (M := M)
              hk c ε δ R hε hδ hR χ f hg hχsource
            have hembed : Continuous (fun p : Set.Icc (0 : ℝ) 1 ×
                SublevelSpace (morseModifiedFunction (M := M) hk c ε δ R χ f) (c - ε) =>
                (p.1, p.2.1)) := by
              fun_prop
            have hmem : ∀ p : Set.Icc (0 : ℝ) 1 ×
                SublevelSpace (morseModifiedFunction (M := M) hk c ε δ R χ f) (c - ε),
                (p.1, p.2.1) ∈ (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ
              {x : M | morseModifiedFunction (M := M) hk c ε δ R χ f x ≤ c - ε} := by
              intro p
              exact ⟨trivial, p.2.2⟩
            simpa [Function.comp_def] using (hcont.comp_continuous hembed hmem)
          exact Continuous.subtype_mk
            (p := fun x : M => x ∈ sublevel (morseModifiedFunction (M := M) hk c ε δ R χ f)
              (c - ε))
            hcontH (by
            intro p
            change morseModifiedFunction (M := M) hk c ε δ R χ f
              (morseModifiedRetractionHomotopy (M := M) hk c ε R χ (1 - (p.1 : ℝ)) p.2.1) ≤
              c - ε
            have ht0 : 0 ≤ 1 - (p.1 : ℝ) := by exact sub_nonneg.mpr p.1.2.2
            have ht1 : 1 - (p.1 : ℝ) ≤ 1 := by
              exact sub_le_self (a := (1 : ℝ)) (b := (p.1 : ℝ)) p.1.2.1
            exact morseModifiedRetractionHomotopy_mem_sublevel (M := M) hk c ε δ R hε hδ
              χ f hχsource ht0 ht1 p.2.2))
      map_zero_left := by
        intro x
        apply Subtype.ext
        simpa [toFun, invFun] using
          (morseModifiedRetractionHomotopy_one (M := M) hk c ε R χ x.1)
      map_one_left := by
        intro x
        apply Subtype.ext
        simpa [toFun, invFun] using
          (morseModifiedRetractionHomotopy_zero (M := M) hk c ε R χ hχsource x.1) }
  let rightHomo : ContinuousMap.Homotopy (toFun.comp invFun)
      (ContinuousMap.id {x : M // x ∈ sublevel f (c - ε) ∪ χ '' cellRange}) :=
    { toFun := ContinuousMap.mk
        (fun p : Set.Icc (0 : ℝ) 1 × {x : M // x ∈ sublevel f (c - ε) ∪ χ '' cellRange} => p.2)
        (by fun_prop)
      map_zero_left := by
        intro x
        apply Subtype.ext
        simpa [toFun, invFun] using
          ((morseModifiedRetraction_eq_self_of_mem_lowerUnion (M := M) hk c ε R hε hεR
            χ f hnorm hχsource x.2).symm)
      map_one_left := by
        intro x
        rfl }
  exact { toFun := toFun, invFun := invFun, left_inv := ⟨leftHomo⟩, right_inv := ⟨rightHomo⟩ }

theorem morseModifiedLowerSublevelHomotopyEquiv_lower {n k : ℕ} (hk : k ≤ n) (c ε δ R : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hR : 4 * ε + 9 * δ ^ 2 / 4 < R ^ 2)
    (hεR : Real.sqrt (2 * ε) ≤ R)
    {M : Type} [TopologicalSpace M] [T2Space M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hg : Continuous (morseModifiedFunction (M := M) hk c ε δ R χ f))
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source) :
    (∀ x : SublevelSpace f (c - ε),
      ((morseModifiedLowerSublevelHomotopyEquiv hk c ε δ R hε hδ hR hεR χ f hg hnorm hχsource).toFun
        ⟨x.1, le_trans (morseModifiedFunction_le_f (M := M) hk c ε δ R hε χ f hnorm x.1)
          (by change f x.1 ≤ c - ε; exact x.2)⟩).1 = x.1) ∧
    (∀ x : SublevelSpace f (c - ε),
      ((morseModifiedLowerSublevelHomotopyEquiv hk c ε δ R hε hδ hR hεR χ f hg hnorm hχsource).invFun
        ⟨x.1, Or.inl x.2⟩).1 = x.1) := by
  constructor
  · intro x
    change morseModifiedRetraction (M := M) hk c ε R χ x.1 = x.1
    exact (morseModifiedRetraction_eq_self_of_mem_lowerUnion (M := M) hk c ε R hε hεR
      χ f hnorm hχsource (Or.inl x.2))
  · intro x
    change x.1 = x.1
    rfl

noncomputable def sublevelInclusionLE {M : Type} [TopologicalSpace M] {f g : M → ℝ}
    (hg_le : ∀ x : M, g x ≤ f x) (a : ℝ) : C(SublevelSpace f a, SublevelSpace g a) :=
  ContinuousMap.mk
    (fun x : SublevelSpace f a => ⟨x.1, le_trans (hg_le x.1) (by change f x.1 ≤ a; exact x.2)⟩)
    (by
      exact Continuous.subtype_mk continuous_subtype_val (by
        intro x
        exact le_trans (hg_le x.1) (by change f x.1 ≤ a; exact x.2)))

noncomputable def sublevelUnionInclusion {M : Type} [TopologicalSpace M] {f : M → ℝ}
    (a : ℝ) (S : Set M) : C(SublevelSpace f a, {x : M // x ∈ sublevel f a ∪ S}) :=
  ContinuousMap.mk
    (fun x : SublevelSpace f a => ⟨x.1, Or.inl x.2⟩)
    (by
      exact Continuous.subtype_mk continuous_subtype_val (by intro x; exact Or.inl x.2))

noncomputable def modifiedLowerSublevelInclusion {n k : ℕ} (hk : k ≤ n) (c ε δ R : ℝ)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hg_le : ∀ x : M, morseModifiedFunction (M := M) hk c ε δ R χ f x ≤ f x) :
    C(SublevelSpace f (c - ε),
      SublevelSpace (morseModifiedFunction (M := M) hk c ε δ R χ f) (c - ε)) :=
  sublevelInclusionLE hg_le (c - ε)

noncomputable def modifiedLowerSublevelUnionInclusion {n k : ℕ} (c ε : ℝ)
    {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ) :
    C(SublevelSpace f (c - ε), {x : M // x ∈ sublevel f (c - ε) ∪ χ '' (Set.range (fun z : ClosedCell k =>
      cellMap (Real.sqrt (2 * ε)) (z : EuclideanSpace ℝ (Fin k))))}) :=
  sublevelUnionInclusion (c - ε) (χ '' (Set.range (fun z : ClosedCell k =>
    cellMap (Real.sqrt (2 * ε)) (z : EuclideanSpace ℝ (Fin k)))))

noncomputable def morseModifiedLowerSublevelHomotopyEquivUnder {n k : ℕ} (hk : k ≤ n)
    (c ε δ R : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hR : 4 * ε + 9 * δ ^ 2 / 4 < R ^ 2)
    (hεR : Real.sqrt (2 * ε) ≤ R)
    {M : Type} [TopologicalSpace M] [T2Space M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (f : M → ℝ)
    (hg : Continuous (morseModifiedFunction (M := M) hk c ε δ R χ f))
    (hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y)
    (hχsource : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source) :
    HomotopyEquivUnder
      (X := SublevelSpace f (c - ε))
      (Y := SublevelSpace (morseModifiedFunction (M := M) hk c ε δ R χ f) (c - ε))
      (Z := {x : M // x ∈ sublevel f (c - ε) ∪ χ '' (Set.range (fun z : ClosedCell k =>
        cellMap (Real.sqrt (2 * ε)) (z : EuclideanSpace ℝ (Fin k))))})
      (toBase := modifiedLowerSublevelInclusion hk c ε δ R χ f
        (morseModifiedFunction_le_f (M := M) hk c ε δ R hε χ f hnorm))
      (fromBase := modifiedLowerSublevelUnionInclusion (M := M) c ε χ f) where
  toFun := (morseModifiedLowerSublevelHomotopyEquiv hk c ε δ R hε hδ hR hεR χ f hg hnorm hχsource).toFun
  invFun := (morseModifiedLowerSublevelHomotopyEquiv hk c ε δ R hε hδ hR hεR χ f hg hnorm hχsource).invFun
  map_toBase := by
    ext x
    change morseModifiedRetraction (M := M) hk c ε R χ x.1 = x.1
    exact morseModifiedRetraction_eq_self_of_mem_lowerUnion (M := M) hk c ε R hε hεR
      χ f hnorm hχsource (Or.inl x.2)
  map_fromBase := by
    ext x
    rfl
  leftInv := by
    let Y : Type := SublevelSpace (morseModifiedFunction (M := M) hk c ε δ R χ f) (c - ε)
    let toFun : C(Y, {x : M // x ∈ sublevel f (c - ε) ∪ χ '' (Set.range (fun z : ClosedCell k =>
      cellMap (Real.sqrt (2 * ε)) (z : EuclideanSpace ℝ (Fin k))))}) :=
      (morseModifiedLowerSublevelHomotopyEquiv hk c ε δ R hε hδ hR hεR χ f hg hnorm hχsource).toFun
    let invFun : C({x : M // x ∈ sublevel f (c - ε) ∪ χ '' (Set.range (fun z : ClosedCell k =>
      cellMap (Real.sqrt (2 * ε)) (z : EuclideanSpace ℝ (Fin k))))}, Y) :=
      (morseModifiedLowerSublevelHomotopyEquiv hk c ε δ R hε hδ hR hεR χ f hg hnorm hχsource).invFun
    let F : (Set.Icc (0 : ℝ) 1) × Y → Y := fun p =>
      Subtype.mk (morseModifiedRetractionHomotopy (M := M) hk c ε R χ (1 - (p.1 : ℝ)) p.2.1)
        (by
          have ht0 : 0 ≤ 1 - (p.1 : ℝ) := by exact sub_nonneg.mpr p.1.2.2
          have ht1 : 1 - (p.1 : ℝ) ≤ 1 := by
            exact sub_le_self (a := (1 : ℝ)) (b := (p.1 : ℝ)) p.1.2.1
          exact morseModifiedRetractionHomotopy_mem_sublevel (M := M) hk c ε δ R hε hδ
            χ f hχsource ht0 ht1 p.2.2)
    have hFcont : Continuous F := by
      have hcont : Continuous (fun p : (Set.Icc (0 : ℝ) 1) × Y =>
          morseModifiedRetractionHomotopy (M := M) hk c ε R χ (1 - (p.1 : ℝ)) p.2.1) := by
        have hcont' := continuousOn_morseModifiedRetractionHomotopy (M := M)
          hk c ε δ R hε hδ hR χ f hg hχsource
        have hembed : Continuous (fun p : (Set.Icc (0 : ℝ) 1) × Y => (p.1, p.2.1)) := by
          exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
        have hmem : ∀ p : (Set.Icc (0 : ℝ) 1) × Y,
            (p.1, p.2.1) ∈ (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ
              {x : M | morseModifiedFunction (M := M) hk c ε δ R χ f x ≤ c - ε} := by
          intro p
          exact ⟨trivial, p.2.2⟩
        simpa [Function.comp_def] using (hcont'.comp_continuous hembed hmem)
      exact Continuous.subtype_mk (p := fun x : M =>
        x ∈ sublevel (morseModifiedFunction (M := M) hk c ε δ R χ f) (c - ε)) hcont (by
        intro p
        change morseModifiedFunction (M := M) hk c ε δ R χ f
          (morseModifiedRetractionHomotopy (M := M) hk c ε R χ (1 - (p.1 : ℝ)) p.2.1) ≤
          c - ε
        have ht0 : 0 ≤ 1 - (p.1 : ℝ) := by exact sub_nonneg.mpr p.1.2.2
        have ht1 : 1 - (p.1 : ℝ) ≤ 1 := by
          exact sub_le_self (a := (1 : ℝ)) (b := (p.1 : ℝ)) p.1.2.1
        exact morseModifiedRetractionHomotopy_mem_sublevel (M := M) hk c ε δ R hε hδ
          χ f hχsource ht0 ht1 p.2.2)
    refine { toHomotopy := { toFun := ContinuousMap.mk F hFcont, map_zero_left := ?_, map_one_left := ?_ }, prop' := ?_ }
    · intro x
      apply Subtype.ext
      simpa [F, invFun, toFun, morseModifiedLowerSublevelHomotopyEquiv] using
        (morseModifiedRetractionHomotopy_one (M := M) hk c ε R χ x.1)
    · intro x
      apply Subtype.ext
      simpa [F, invFun, toFun] using
        (morseModifiedRetractionHomotopy_zero (M := M) hk c ε R χ hχsource x.1)
    · intro t x hx
      rcases hx with ⟨y, rfl⟩
      apply Subtype.ext
      calc
        (F (t, modifiedLowerSublevelInclusion hk c ε δ R χ f
            (morseModifiedFunction_le_f (M := M) hk c ε δ R hε χ f hnorm) y)).1 =
            morseModifiedRetractionHomotopy (M := M) hk c ε R χ (1 - (t : ℝ)) y.1 := by
          simp [F, modifiedLowerSublevelInclusion, sublevelInclusionLE]
        _ = y.1 :=
          morseModifiedRetractionHomotopy_eq_self_of_mem_lowerUnion (M := M) hk c ε R hε hεR
            χ f hnorm hχsource (Or.inl y.2)
        _ = ((invFun.comp toFun)
            (modifiedLowerSublevelInclusion hk c ε δ R χ f
              (morseModifiedFunction_le_f (M := M) hk c ε δ R hε χ f hnorm) y)).1 := by
          symm
          calc
            ((invFun.comp toFun)
                (modifiedLowerSublevelInclusion hk c ε δ R χ f
                  (morseModifiedFunction_le_f (M := M) hk c ε δ R hε χ f hnorm) y)).1 =
                ((morseModifiedLowerSublevelHomotopyEquiv hk c ε δ R hε hδ hR hεR χ f hg hnorm hχsource).toFun
                  (modifiedLowerSublevelInclusion hk c ε δ R χ f
                    (morseModifiedFunction_le_f (M := M) hk c ε δ R hε χ f hnorm) y)).1 := by
              rfl
            _ = y.1 := (morseModifiedLowerSublevelHomotopyEquiv_lower hk c ε δ R hε hδ hR hεR χ f hg hnorm hχsource).1 y
  rightInv := by
    let Z : Type := {x : M // x ∈ sublevel f (c - ε) ∪ χ '' (Set.range (fun z : ClosedCell k =>
      cellMap (Real.sqrt (2 * ε)) (z : EuclideanSpace ℝ (Fin k))))}
    have h : (morseModifiedLowerSublevelHomotopyEquiv hk c ε δ R hε hδ hR hεR χ f hg hnorm hχsource).toFun.comp
        (morseModifiedLowerSublevelHomotopyEquiv hk c ε δ R hε hδ hR hεR χ f hg hnorm hχsource).invFun =
        ContinuousMap.id Z := by
      ext x
      calc
        ((morseModifiedLowerSublevelHomotopyEquiv hk c ε δ R hε hδ hR hεR χ f hg hnorm hχsource).toFun
          ((morseModifiedLowerSublevelHomotopyEquiv hk c ε δ R hε hδ hR hεR χ f hg hnorm hχsource).invFun x)).1
            = morseModifiedRetraction (M := M) hk c ε R χ x.1 := rfl
        _ = x.1 := (morseModifiedRetraction_eq_self_of_mem_lowerUnion (M := M) hk c ε R hε hεR
          χ f hnorm hχsource x.2)
    exact (ContinuousMap.HomotopyRel.refl (ContinuousMap.id Z)
      (Set.range (modifiedLowerSublevelUnionInclusion (M := M) c ε χ f))).cast h.symm rfl

end ManifoldCellAttachment

end
end DifferentialGeometry.Topology.Morse
