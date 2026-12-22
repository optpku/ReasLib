/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Handle.Attachment.Basic
import ReasLib.Geometry.DifferentialGeometry.Topology.Handle.Manifold
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.RegularLevel.Sublevel

/-! # Handle embeddings in a Morse chart

Transport the cocore, collar and standard handle into a manifold by a Morse chart. The
attaching embedding identifies the adjunction space with the union of the lower sublevel
and the embedded handle. The extreme indices are treated separately. -/

namespace DifferentialGeometry.Topology.Morse

open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Analysis.ODE
open scoped _root_.Topology _root_.Manifold ContDiff

noncomputable section

namespace ManifoldCellAttachment

open CellAttachment

private def openPartialHomeomorphSourceHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (ψ : OpenPartialHomeomorph X Y) : ψ.source ≃ₜ ψ.target :=
  { toFun := fun x => ⟨ψ x, ψ.map_source x.2⟩
    invFun := fun y => ⟨ψ.symm y, ψ.map_target y.2⟩
    left_inv := by
      intro x
      apply Subtype.ext
      exact ψ.left_inv x.2
    right_inv := by
      intro y
      apply Subtype.ext
      exact ψ.right_inv y.2
    continuous_toFun := by
      exact (Topology.IsInducing.subtypeVal.continuous_iff).2
        (continuousOn_iff_continuous_domRestrict.mp ψ.continuousOn_toFun)
    continuous_invFun := by
      exact (Topology.IsInducing.subtypeVal.continuous_iff).2
        (continuousOn_iff_continuous_domRestrict.mp ψ.continuousOn_invFun) }

private def subtypeSubtypeOfSubset {X : Type} [TopologicalSpace X] {s t : Set X} (hst : s ⊆ t) :
    {x : X // x ∈ s} ≃ₜ {x : {x : X // x ∈ t} // x.1 ∈ s} where
  toFun := fun x => ⟨⟨x.1, hst x.2⟩, x.2⟩
  invFun := fun x => ⟨x.1.1, x.2⟩
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  continuous_toFun := by
    fun_prop
  continuous_invFun := by
    fun_prop

private def subtypeSubtypeValHomeo {X : Type} [TopologicalSpace X] {s t : Set X} (ht : t ⊆ s) :
    {x : {y : X // y ∈ s} // x.1 ∈ t} ≃ₜ {x : X // x ∈ t} where
  toFun := fun x => ⟨x.1.1, x.2⟩
  invFun := fun x => ⟨⟨x.1, ht x.2⟩, x.2⟩
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  continuous_toFun := by
    fun_prop
  continuous_invFun := by
    fun_prop

private def homeoRestrictPred {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B)
    (p : A → Prop) (q : B → Prop) (hpq : ∀ a, p a ↔ q (h a)) :
    {a : A // p a} ≃ₜ {b : B // q b} where
  toFun := fun a => ⟨h a.1, (hpq a.1).1 a.2⟩
  invFun := fun b => ⟨h.symm b.1, (hpq (h.symm b.1)).2 (by
    have hb : q b.1 := b.2
    have hround : h (h.symm b.1) = b.1 := h.apply_symm_apply b.1
    simpa [hround] using hb)⟩
  left_inv := by
    intro a
    apply Subtype.ext
    exact h.symm_apply_apply a.1
  right_inv := by
    intro b
    apply Subtype.ext
    exact h.apply_symm_apply b.1
  continuous_toFun := by
    fun_prop
  continuous_invFun := by
    fun_prop

private def subtypeAndNestedHomeo {X : Type} [TopologicalSpace X] (p q : X → Prop) :
    {x : X // p x ∧ q x} ≃ₜ {x : {x : X // p x} // q x.1} where
  toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def andSwapHomeo {X : Type} [TopologicalSpace X] (p q : X → Prop) :
    {x : X // p x ∧ q x} ≃ₜ {x : X // q x ∧ p x} where
  toFun := fun x => ⟨x.1, ⟨x.2.2, x.2.1⟩⟩
  invFun := fun x => ⟨x.1, ⟨x.2.2, x.2.1⟩⟩
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def subtypeSetHomeomorph {X : Type} [TopologicalSpace X] {s t : Set X} (h : s = t) :
    {x : X // x ∈ s} ≃ₜ {x : X // x ∈ t} where
  toFun := fun x => ⟨x.1, by rw [← h]; exact x.2⟩
  invFun := fun x => ⟨x.1, by rw [h]; exact x.2⟩
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

structure MorseChart (n k : ℕ) (hk : k ≤ n) (c : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ (MorseModel n) H) (f : M → ℝ) where
  p : M
  R : ℝ
  smoothRadius : ℝ
  ε : ℝ
  χ : OpenPartialHomeomorph (MorseModel n) M
  map_zero : χ 0 = p
  radius_pos : 0 < R
  smoothRadius_pos : 0 < smoothRadius
  epsilon_pos : 0 < ε
  sqrt_two_epsilon_le_radius : Real.sqrt (2 * ε) ≤ R
  normalForm_on : ∀ y : MorseModel n, morseNorm n y ≤ R →
    f (χ y) = morseNormalForm hk c y
  closedBall_subset_source : ∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source
  contMDiffOn : ContMDiffOn 𝓘(ℝ, MorseModel n) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ
    (Metric.ball (0 : MorseModel n) smoothRadius)
  symm_contMDiffOn : ContMDiffOn I 𝓘(ℝ, MorseModel n) (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ.symm
    (χ '' Metric.ball (0 : MorseModel n) smoothRadius)

noncomputable def morseChart {n : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel n) H) [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (p : M) (c : ℝ) (k : ℕ) (hk : k ≤ n)
    (hnd : IsNondegenerateCriticalPointAt I f p)
    (hindex : sigNeg (chartHessianAt (g := fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) = k)
    (hfp : f p = c) : MorseChart n k hk c I f := by
  let hdata := morse_lemma I f hf p k hk hnd hindex
  let R : ℝ := Classical.choose hdata
  have hR : 0 < R ∧ ∃ χ : OpenPartialHomeomorph (MorseModel n) M,
      (0 : MorseModel n) ∈ χ.source ∧ p ∈ χ.target ∧ χ 0 = p ∧
      (∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source) ∧
      (∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk (f p) y) ∧
      ContMDiffAt 𝓘(ℝ, MorseModel n) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ 0 ∧
      ContMDiffAt I 𝓘(ℝ, MorseModel n) (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ.symm p ∧
      ∃ R' : ℝ, 0 < R' ∧
        ContMDiffOn 𝓘(ℝ, MorseModel n) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ (Metric.ball (0 : MorseModel n) R') ∧
        ContMDiffOn I 𝓘(ℝ, MorseModel n) (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ.symm
          (χ '' Metric.ball (0 : MorseModel n) R') := Classical.choose_spec hdata
  rcases hR with ⟨hRpos, hχ⟩
  let χ : OpenPartialHomeomorph (MorseModel n) M := Classical.choose hχ
  have hχspec : (0 : MorseModel n) ∈ χ.source ∧ p ∈ χ.target ∧ χ 0 = p ∧
      (∀ y : MorseModel n, morseNorm n y ≤ R → y ∈ χ.source) ∧
      (∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk (f p) y) ∧
      ContMDiffAt 𝓘(ℝ, MorseModel n) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ 0 ∧
      ContMDiffAt I 𝓘(ℝ, MorseModel n) (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ.symm p ∧
      ∃ R' : ℝ, 0 < R' ∧
        ContMDiffOn 𝓘(ℝ, MorseModel n) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ (Metric.ball (0 : MorseModel n) R') ∧
        ContMDiffOn I 𝓘(ℝ, MorseModel n) (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ.symm
          (χ '' Metric.ball (0 : MorseModel n) R') := Classical.choose_spec hχ
  rcases hχspec with ⟨hχ0src, hχ0tgt, hχ0val, hχsource, hnorm0, hχmd, hχsmd, htail⟩
  let R' : ℝ := Classical.choose htail
  have hR'tail : 0 < R' ∧
      ContMDiffOn 𝓘(ℝ, MorseModel n) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ (Metric.ball (0 : MorseModel n) R') ∧
      ContMDiffOn I 𝓘(ℝ, MorseModel n) (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ.symm
        (χ '' Metric.ball (0 : MorseModel n) R') := Classical.choose_spec htail
  rcases hR'tail with ⟨hR'pos, hχon, hχsymmOn⟩
  have hnorm : ∀ y : MorseModel n, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk c y := by
    intro y hy
    rw [← hfp]
    exact hnorm0 y hy
  let ε : ℝ := R ^ 2 / 4
  have hεpos : 0 < ε := by dsimp [ε]; positivity
  have hεR : Real.sqrt (2 * ε) ≤ R := by
    dsimp [ε]
    have hRnonneg : 0 ≤ R := le_of_lt hRpos
    have hsq : (Real.sqrt (2 * (R ^ 2 / 4))) ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * (R ^ 2 / 4))]
      ring_nf
      nlinarith only [sq_nonneg R]
    have habs := sq_le_sq.mp hsq
    calc
      Real.sqrt (2 * (R ^ 2 / 4)) = |Real.sqrt (2 * (R ^ 2 / 4))| :=
        (abs_of_nonneg (Real.sqrt_nonneg _)).symm
      _ ≤ |R| := habs
      _ = R := abs_of_nonneg hRnonneg
  exact MorseChart.mk p R R' ε χ hχ0val hRpos hR'pos hεpos hεR hnorm hχsource hχon hχsymmOn

theorem isOpen_chiBallImage {n : ℕ} {M : Type} [TopologicalSpace M]
    (χ : OpenPartialHomeomorph (MorseModel n) M) (R : ℝ)
    (hsrc : ∀ y : MorseModel n, morseNorm n y < R → y ∈ χ.source) :
    IsOpen (χ '' {y : MorseModel n | morseNorm n y < R}) := by
  have hnorm : Continuous (fun y : MorseModel n => morseNorm n y) := by
    dsimp [morseNorm]
    exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ))
  let U : Set (MorseModel n) := {y : MorseModel n | morseNorm n y < R}
  have hU : IsOpen U := isOpen_lt hnorm continuous_const
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  have hxsrc : x ∈ χ.source := hsrc x hx
  have hmem : χ.symm (χ x) ∈ U := by
    have hl := χ.left_inv hxsrc
    simpa [U, hl] using hx
  have hcontAt : ContinuousAt χ.symm (χ x) := by
    have hw : ContinuousWithinAt χ.symm χ.target (χ x) :=
      χ.continuousOn_invFun (χ x) (χ.map_source hxsrc)
    exact hw.continuousAt (IsOpen.mem_nhds χ.open_target (χ.map_source hxsrc))
  have hpre : χ.symm ⁻¹' U ∈ nhds (χ x) :=
    hcontAt.preimage_mem_nhds (IsOpen.mem_nhds hU hmem)
  refine Filter.mem_of_superset (Filter.inter_mem hpre (IsOpen.mem_nhds χ.open_target (χ.map_source hxsrc))) ?_
  intro w hw
  rcases hw with ⟨hwsymm, hwtgt⟩
  exact ⟨χ.symm w, hwsymm, χ.right_inv hwtgt⟩

theorem isCompact_morseCollarClosedBall (m : ℕ) (R : ℝ) :
    IsCompact ({y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R}) := by
  have hnorm : Continuous (fun y : MorseModel (m + 1) => morseNorm (m + 1) y) := by
    dsimp [morseNorm]
    exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal))
      (β := fun _ : Fin (m + 1) => ℝ))
  have hclosed : IsClosed {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R} :=
    isClosed_le hnorm continuous_const
  have hsub : {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R} ⊆
      Metric.closedBall (0 : MorseModel (m + 1)) R := by
    intro y hy
    simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using
      (le_trans (morseNorm_piNorm_le y) hy)
  exact (isCompact_closedBall (0 : MorseModel (m + 1)) R).of_isClosed_subset hclosed hsub

def cellEmbedding {n k : ℕ} (hk : k ≤ n) (c : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f) : ClosedCell k → M :=
  fun x => data.χ (cellMap (Real.sqrt (2 * data.ε)) (x : EuclideanSpace ℝ (Fin k)))

noncomputable def cocoreAttachingMap {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H}
    {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 ≤ ε) (hδ : r ^ 2 / 2 < δ) (hεr : Real.sqrt (2 * ε + r ^ 2) ≤ data.R)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (v : (x : M) → TangentSpace I x)
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε) (c + δ),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v) :
    CellBoundary k × ClosedCell (n - k) → LevelSetSpace f (c - ε) :=
  fun p =>
    let u : EuclideanSpace ℝ (Fin k) := p.1
    let w : EuclideanSpace ℝ (Fin (n - k)) := p.2
    let y : MorseModel n := recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) u)) (r • w)
    let x : M := data.χ y
    let T : ℝ := r ^ 2 * ‖w‖ ^ 2 / 2
    ⟨curveAt v hcomplete x T, by
      have hnormb : morseNorm n y ≤ data.R := by
        exact le_trans (morseNorm_recombine_cellMap_bound hk ε r hε u p.1.2 w p.2.2) hεr
      have hy : y ∈ data.χ.source := data.closedBall_subset_source y hnormb
      have hTge : 0 ≤ T := by
        dsimp [T]
        positivity
      have hval : f x = c - ε + T := by
        have hnorm := data.normalForm_on y hnormb
        have hrecomb := morseNormalForm_recombine_cellMap hk c ε hε u (r • w)
        rw [hnorm]
        rw [hrecomb]
        have hnorm2 : ‖(r • w : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 = r ^ 2 * ‖w‖ ^ 2 := by
          rw [norm_smul]
          rw [Real.norm_eq_abs]
          rw [mul_pow]
          rw [sq_abs]
        rw [hnorm2, p.1.2]
        dsimp [T]
        ring_nf
      have hw : ‖w‖ ^ 2 ≤ 1 := by
        have hneg : -1 ≤ ‖w‖ := by linarith [norm_nonneg w]
        exact (sq_le_sq' hneg p.2.2).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
      have hTle : T < δ := by
        dsimp [T]
        nlinarith only [hδ, hw, sq_nonneg r]
      have hstart : x ∈ f ⁻¹' Set.Icc (c - ε) (c + δ) := by
        change c - ε ≤ f x ∧ f x ≤ c + δ
        rw [hval]
        constructor
        · linarith [hTge]
        · linarith
      have hstayFwd : ∀ s ∈ Set.Icc (0 : ℝ) T, curveAt v hcomplete x s ∈ f ⁻¹' Set.Icc (c - ε) (c + δ) := by
        intro s hs
        have hrb := f_rate_bounds_of_integralCurve f hf v hrate
          (hγ := curveAt_integralCurve v hcomplete x) (t := s) hs.1
        have hrb' : c - ε + T - s ≤ f (curveAt v hcomplete x s) ∧
            f (curveAt v hcomplete x s) ≤ c - ε + T := by
          simpa [curveAt_zero v hcomplete x, hval] using hrb
        change c - ε ≤ f (curveAt v hcomplete x s) ∧ f (curveAt v hcomplete x s) ≤ c + δ
        constructor
        · linarith [hs.2]
        · linarith [hTle]
      have hEq := f_eq_sub_of_integralCurve_on_strip f hf v hdfOn
        (hγ := curveAt_integralCurve v hcomplete x) (t := T) hTge hstayFwd
      change f (curveAt v hcomplete x T) = c - ε
      rw [hEq, curveAt_zero v hcomplete x, hval]
      ring_nf⟩

theorem cocoreAttachingMap_value {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H}
    {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 ≤ ε) (hδ : r ^ 2 / 2 < δ) (hεr : Real.sqrt (2 * ε + r ^ 2) ≤ data.R)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (v : (x : M) → TangentSpace I x)
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε) (c + δ),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v)
    (p : CellBoundary k × ClosedCell (n - k)) :
    f ((cocoreAttachingMap hk c ε r δ data hε hδ hεr hf v hdfOn hrate hcomplete p).1) = c - ε := by
  change f (curveAt v hcomplete (data.χ
    (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) (p.1 : EuclideanSpace ℝ (Fin k))))
      (r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))))
    (r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 / 2)) = c - ε
  let u : EuclideanSpace ℝ (Fin k) := p.1
  let w : EuclideanSpace ℝ (Fin (n - k)) := p.2
  let y : MorseModel n := recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) u)) (r • w)
  let x : M := data.χ y
  let T : ℝ := r ^ 2 * ‖w‖ ^ 2 / 2
  have hnormb : morseNorm n y ≤ data.R := by
    exact le_trans (morseNorm_recombine_cellMap_bound hk ε r hε u p.1.2 w p.2.2) hεr
  have hTge : 0 ≤ T := by
    dsimp [T]
    positivity
  have hval : f x = c - ε + T := by
    have hnorm := data.normalForm_on y hnormb
    have hrecomb := morseNormalForm_recombine_cellMap hk c ε hε u (r • w)
    rw [hnorm]
    rw [hrecomb]
    have hnorm2 : ‖(r • w : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 = r ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_smul]
      rw [Real.norm_eq_abs]
      rw [mul_pow]
      rw [sq_abs]
    rw [hnorm2, p.1.2]
    dsimp [T]
    ring_nf
  have hw : ‖w‖ ^ 2 ≤ 1 := by
    have hneg : -1 ≤ ‖w‖ := by linarith [norm_nonneg w]
    exact (sq_le_sq' hneg p.2.2).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hTle : T < δ := by
    dsimp [T]
    nlinarith only [hδ, hw, sq_nonneg r]
  have hstayFwd : ∀ s ∈ Set.Icc (0 : ℝ) T, curveAt v hcomplete x s ∈ f ⁻¹' Set.Icc (c - ε) (c + δ) := by
    intro s hs
    have hrb := f_rate_bounds_of_integralCurve f hf v hrate
      (hγ := curveAt_integralCurve v hcomplete x) (t := s) hs.1
    have hrb' : c - ε + T - s ≤ f (curveAt v hcomplete x s) ∧
        f (curveAt v hcomplete x s) ≤ c - ε + T := by
      simpa [curveAt_zero v hcomplete x, hval] using hrb
    change c - ε ≤ f (curveAt v hcomplete x s) ∧ f (curveAt v hcomplete x s) ≤ c + δ
    constructor
    · linarith [hs.2]
    · linarith [hTle]
  have hEq := f_eq_sub_of_integralCurve_on_strip f hf v hdfOn
    (hγ := curveAt_integralCurve v hcomplete x) (t := T) hTge hstayFwd
  change f (curveAt v hcomplete x T) = c - ε
  rw [hEq, curveAt_zero v hcomplete x, hval]
  ring_nf

theorem attachingRegionContMDiff_of {n k : ℕ}
    (F : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → MorseModel n)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    [NeZero k] [NeZero (n - k)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin ((n - k - 1) + 1))) _ _
      (ModelProd (EuclideanSpace ℝ (Fin (k - 1))) (EuclideanHalfSpace ((n - k - 1) + 1))) _
      ((𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1)))
      (AttachingRegion k (n - k)) _ (attachingRegionChartedSpace k (n - k))
      (MorseModel n) _ _ (MorseModel n) _
      (𝓘(ℝ, MorseModel n)) (MorseModel n) _ _
      (⊤ : ℕ∞)
      (fun p : AttachingRegion k (n - k) =>
        F ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (k - 1))) (CellBoundary k) :=
    cellBoundaryChartedSpace k
  let _ : ChartedSpace (EuclideanHalfSpace ((n - k - 1) + 1)) (ClosedCell (n - k)) :=
    closedCellChartedSpace (n - k)
  let _ : ChartedSpace (EuclideanHalfSpace ((n - k - 1) + 1)) (ClosedCell ((n - k - 1) + 1)) :=
    closedCellChartedSpaceSucc (n - k - 1)
  let _ : IsManifold (𝓡 (k - 1)) (⊤ : ℕ∞) (CellBoundary k) := cellBoundaryIsManifold k
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1)) (⊤ : ℕ∞)
      (ClosedCell ((n - k - 1) + 1)) := closedCellIsManifold (n - k - 1)
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1)) (⊤ : ℕ∞)
      (ClosedCell (n - k)) :=
    isManifoldOfHomeomorph (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1))
      (closedCellReindexHomeo (n - k))
  have h1 : ContMDiff (𝓡 (k - 1)) (𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (⊤ : ℕ∞)
      (fun u : CellBoundary k => (u : EuclideanSpace ℝ (Fin k))) :=
    cellBoundaryInclusion_contMDiff k
  have h2 : ContMDiff (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)))) (⊤ : ℕ∞)
      (fun v : ClosedCell (n - k) => (v : EuclideanSpace ℝ (Fin (n - k)))) :=
    closedCellInclusion_contMDiff_of (n - k)
  have hprod : ContMDiff ((𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1)))
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin k))).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))))) (⊤ : ℕ∞)
      (fun p : AttachingRegion k (n - k) =>
        ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
    exact ContMDiff.prodMap h1 h2
  have hF' : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin k))).prod
        (𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)))))
      (𝓘(ℝ, MorseModel n)) (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => F q) := by
    rw [contMDiff_iff]
    constructor
    · exact hF.continuous
    · intro x y
      apply hF.contDiffOn.congr
      intro q hq
      simp [extChartAt, chartAt_self_eq]
  have hfun : (fun p : AttachingRegion k (n - k) =>
        F ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) =
      (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => F q) ∘
        (fun p : AttachingRegion k (n - k) =>
          ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
    funext p
    rfl
  rw [hfun]
  exact hF'.comp hprod

theorem attachingRegionRecombine_contMDiff {n k : ℕ} (hk : k ≤ n) (r ε : ℝ)
    [NeZero k] [NeZero (n - k)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin ((n - k - 1) + 1))) _ _
      (ModelProd (EuclideanSpace ℝ (Fin (k - 1))) (EuclideanHalfSpace ((n - k - 1) + 1))) _
      ((𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1)))
      (AttachingRegion k (n - k)) _ (attachingRegionChartedSpace k (n - k))
      (MorseModel n) _ _ (MorseModel n) _
      (𝓘(ℝ, MorseModel n)) (MorseModel n) _ _
      (⊤ : ℕ∞)
      (fun p : AttachingRegion k (n - k) =>
        recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) (p.1 : EuclideanSpace ℝ (Fin k))))
          (r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (k - 1))) (CellBoundary k) :=
    cellBoundaryChartedSpace k
  let _ : ChartedSpace (EuclideanHalfSpace ((n - k - 1) + 1)) (ClosedCell (n - k)) :=
    closedCellChartedSpace (n - k)
  let _ : ChartedSpace (EuclideanHalfSpace ((n - k - 1) + 1)) (ClosedCell ((n - k - 1) + 1)) :=
    closedCellChartedSpaceSucc (n - k - 1)
  let _ : IsManifold (𝓡 (k - 1)) (⊤ : ℕ∞) (CellBoundary k) := cellBoundaryIsManifold k
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1)) (⊤ : ℕ∞)
      (ClosedCell ((n - k - 1) + 1)) := closedCellIsManifold (n - k - 1)
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1)) (⊤ : ℕ∞)
      (ClosedCell (n - k)) :=
    isManifoldOfHomeomorph (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1))
      (closedCellReindexHomeo (n - k))
  have h1 : ContMDiff (𝓡 (k - 1)) (𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (⊤ : ℕ∞)
      (fun u : CellBoundary k => (u : EuclideanSpace ℝ (Fin k))) :=
    cellBoundaryInclusion_contMDiff k
  have h2 : ContMDiff (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)))) (⊤ : ℕ∞)
      (fun v : ClosedCell (n - k) => (v : EuclideanSpace ℝ (Fin (n - k)))) :=
    closedCellInclusion_contMDiff_of (n - k)
  have hprod : ContMDiff ((𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1)))
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin k))).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))))) (⊤ : ℕ∞)
      (fun p : AttachingRegion k (n - k) =>
        ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
    exact ContMDiff.prodMap h1 h2
  have hF : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin k))).prod
        (𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)))))
      (𝓘(ℝ, MorseModel n)) (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) q.1)) (r • q.2)) := by
    rw [contMDiff_iff]
    constructor
    · exact (recombine_contDiff hk r ε).continuous
    · intro x y
      apply (recombine_contDiff hk r ε).contDiffOn.congr
      intro q hq
      simp [extChartAt, chartAt_self_eq]
  have hfun : (fun p : AttachingRegion k (n - k) =>
        recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) (p.1 : EuclideanSpace ℝ (Fin k))))
          (r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))) =
      (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) q.1)) (r • q.2)) ∘
        (fun p : AttachingRegion k (n - k) =>
          ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
    funext p
    rfl
  rw [hfun]
  exact hF.comp hprod

theorem contMDiff_cocoreAttachingMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 ≤ ε) (hδ : r ^ 2 / 2 < δ) (hεr : Real.sqrt (2 * ε + r ^ 2) ≤ data.R)
    (hRltR' : data.R < data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε) (c + δ),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v)
    [NeZero k] [NeZero (m + 1 - k)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin ((m + 1 - k - 1) + 1))) _ _
      (ModelProd (EuclideanSpace ℝ (Fin (k - 1))) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) _
      ((𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      (AttachingRegion k (m + 1 - k)) _ (attachingRegionChartedSpace k (m + 1 - k))
      (MorseModel m) _ _ (MorseModel m) _
      (𝓘(ℝ, MorseModel m)) (LevelSetSpace f (c - ε)) _
      (manifoldLevelSetChartedSpace I f (c - ε) hf hreg)
      (⊤ : ℕ∞)
      (cocoreAttachingMap hk c ε r δ data hε hδ hεr hf v hdfOn hrate hcomplete) := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (k - 1))) (CellBoundary k) :=
    cellBoundaryChartedSpace k
  let _ : ChartedSpace (EuclideanHalfSpace ((m + 1 - k - 1) + 1)) (ClosedCell (m + 1 - k)) :=
    closedCellChartedSpace (m + 1 - k)
  let _ : ChartedSpace (EuclideanHalfSpace ((m + 1 - k - 1) + 1)) (ClosedCell ((m + 1 - k - 1) + 1)) :=
    closedCellChartedSpaceSucc (m + 1 - k - 1)
  let _ : IsManifold (𝓡 (k - 1)) (⊤ : ℕ∞) (CellBoundary k) := cellBoundaryIsManifold k
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)) (⊤ : ℕ∞)
      (ClosedCell ((m + 1 - k - 1) + 1)) := closedCellIsManifold (m + 1 - k - 1)
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)) (⊤ : ℕ∞)
      (ClosedCell (m + 1 - k)) :=
    isManifoldOfHomeomorph (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1))
      (closedCellReindexHomeo (m + 1 - k))
  let _ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin (k - 1)))
      (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) (AttachingRegion k (m + 1 - k)) :=
    attachingRegionChartedSpace k (m + 1 - k)
  let _ : ChartedSpace (MorseModel m) (LevelSetSpace f (c - ε)) :=
    manifoldLevelSetChartedSpace I f (c - ε) hf hreg
  let Iatt : ModelWithCorners ℝ
      (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin ((m + 1 - k - 1) + 1)))
      (ModelProd (EuclideanSpace ℝ (Fin (k - 1))) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) :=
    (𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1))
  let _ : IsManifold Iatt (⊤ : ℕ∞) (AttachingRegion k (m + 1 - k)) :=
    attachingRegionIsManifold k (m + 1 - k)
  have hrecomb : ContMDiff Iatt (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) =>
        recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) (p.1 : EuclideanSpace ℝ (Fin k))))
          (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k))))) := by
    simpa [Iatt] using (attachingRegionRecombine_contMDiff hk r ε)
  have hrecombOn : ContMDiffOn Iatt (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) =>
        recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) (p.1 : EuclideanSpace ℝ (Fin k))))
          (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k))))) Set.univ := by
    rw [contMDiffOn_univ]
    exact hrecomb
  have hball : ∀ p : AttachingRegion k (m + 1 - k),
      recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) (p.1 : EuclideanSpace ℝ (Fin k))))
          (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))) ∈
        Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    intro p
    have hnormb : morseNorm (m + 1)
        (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) (p.1 : EuclideanSpace ℝ (Fin k))))
          (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k))))) ≤ data.R := by
      exact le_trans (morseNorm_recombine_cellMap_bound hk ε r hε (p.1 : EuclideanSpace ℝ (Fin k))
        p.1.2 (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k))) p.2.2) hεr
    have hlt : ‖(recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) (p.1 : EuclideanSpace ℝ (Fin k))))
          (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))))‖ < data.smoothRadius :=
      lt_of_le_of_lt (morseNorm_piNorm_le (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε))
        (p.1 : EuclideanSpace ℝ (Fin k)))) (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k))))))
        (lt_of_le_of_lt hnormb hRltR')
    simpa [Metric.mem_ball, dist_eq_norm] using hlt
  have hχ : ContMDiffOn Iatt I (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) =>
        data.χ (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) (p.1 : EuclideanSpace ℝ (Fin k))))
          (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))))) Set.univ := by
    refine data.contMDiffOn.comp hrecombOn ?_
    intro p hp
    exact hball p
  have hT : ContMDiff Iatt (𝓘(ℝ, ℝ)) (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) =>
        r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 / 2) := by
    have hT' : ContMDiff (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1))
        (𝓘(ℝ, ℝ)) (⊤ : ℕ∞)
        (fun v : ClosedCell (m + 1 - k) =>
          r ^ 2 * ‖(v : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 / 2) := by
      have hinc : ContMDiff (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1))
          (𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1 - k)))) (⊤ : ℕ∞)
          (fun v : ClosedCell (m + 1 - k) => (v : EuclideanSpace ℝ (Fin (m + 1 - k)))) :=
        closedCellInclusion_contMDiff_of (m + 1 - k)
      have hnorm : ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanSpace ℝ (Fin (m + 1 - k)) =>
          r ^ 2 * ‖w‖ ^ 2 / 2) := by
        have hnorm2 : ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanSpace ℝ (Fin (m + 1 - k)) =>
            ‖w‖ ^ 2) := contDiff_norm_sq ℝ
        simpa [div_eq_mul_inv] using (contDiff_const.mul hnorm2).mul contDiff_const
      exact (contMDiff_iff_contDiff.mpr hnorm).comp hinc
    have hsnd : ContMDiff Iatt (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1))
        (⊤ : ℕ∞)
        (fun p : AttachingRegion k (m + 1 - k) => p.2) := by
      simpa [Iatt] using (contMDiff_snd (I := 𝓡 (k - 1))
        (J := modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1))
        (n := (⊤ : ℕ∞)))
    exact hT'.comp hsnd
  have hpair : ContMDiff Iatt ((𝓘(ℝ, ℝ)).prod I) (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) =>
        (r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 / 2,
          data.χ (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) (p.1 : EuclideanSpace ℝ (Fin k))))
            (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k))))))) := by
    have hχ' : ContMDiff Iatt I (⊤ : ℕ∞)
        (fun p : AttachingRegion k (m + 1 - k) =>
          data.χ (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) (p.1 : EuclideanSpace ℝ (Fin k))))
            (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))))) := by
      rw [← contMDiffOn_univ]
      exact hχ
    exact ContMDiff.prodMk hT hχ'
  have hflow : ContMDiff ((𝓘(ℝ, ℝ)).prod I) I (⊤ : ℕ∞)
      (fun q : ℝ × M =>
        curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) q.2 q.1) :=
    contMDiff_globalFlow_joint_of_compactSupport (E := MorseModel (m + 1)) (I := I)
      (v := v) (hv := hv) (hsupp := hsupp)
  have hflowComp : ContMDiff Iatt I (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) =>
        curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp)
          (data.χ (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) (p.1 : EuclideanSpace ℝ (Fin k))))
            (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k))))))
          (r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 / 2)) :=
    hflow.comp hpair
  have hwitness : ∀ p : AttachingRegion k (m + 1 - k),
      curveAt v hcomplete (data.χ (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε))
            (p.1 : EuclideanSpace ℝ (Fin k)))) (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k))))))
          (r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 / 2) =
      curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp)
          (data.χ (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε))
            (p.1 : EuclideanSpace ℝ (Fin k)))) (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k))))))
          (r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 / 2) := by
    intro p
    exact curveAt_hcomplete_irrel (E := MorseModel (m + 1)) (I := I) v
      (hv := (hv.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by
        exact_mod_cast (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞))))) hcomplete
      (exists_globalIntegralCurve_of_compactSupport v hv hsupp)
      (data.χ (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε))
        (p.1 : EuclideanSpace ℝ (Fin k)))) (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k))))))
      (r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 / 2)
  have hflowComp' : ContMDiff Iatt I (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) =>
        curveAt v hcomplete (data.χ (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε))
              (p.1 : EuclideanSpace ℝ (Fin k)))) (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k))))))
          (r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 / 2)) := by
    refine hflowComp.congr ?_
    intro p
    exact (hwitness p).symm
  have hFa : ∀ p : AttachingRegion k (m + 1 - k),
      f (curveAt v hcomplete (data.χ (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε))
              (p.1 : EuclideanSpace ℝ (Fin k)))) (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k))))))
          (r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 / 2)) = c - ε := by
    intro p
    simpa [cocoreAttachingMap] using (cocoreAttachingMap_value hk c ε r δ data hε hδ hεr hf v
      hdfOn hrate hcomplete p)
  have hfac : ContMDiff Iatt (𝓘(ℝ, MorseModel m)) (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) =>
        (⟨curveAt v hcomplete (data.χ (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε))
                (p.1 : EuclideanSpace ℝ (Fin k)))) (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k))))))
            (r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 / 2), hFa p⟩ :
          LevelSetSpace f (c - ε))) :=
    contMDiff_levelSet_factor I f (c - ε) hf hreg
      (IX := Iatt) (F := fun p : AttachingRegion k (m + 1 - k) =>
        curveAt v hcomplete (data.χ (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε))
            (p.1 : EuclideanSpace ℝ (Fin k)))) (r • (p.2 : EuclideanSpace ℝ (Fin (m + 1 - k))))))
          (r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 / 2))
      (hF := hflowComp') (hFa := hFa)
  refine hfac.congr ?_
  intro p
  apply Subtype.ext
  rfl

noncomputable def cocoreModelPoint {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (p : CellBoundary k × ClosedCell (n - k)) : MorseModel n :=
  recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
      (p.1 : EuclideanSpace ℝ (Fin k)))) (r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))

theorem cocoreModelPoint_norm_le {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) (hε : 0 ≤ ε)
    (p : CellBoundary k × ClosedCell (n - k)) :
    morseNorm n (cocoreModelPoint hk ε r p) ≤ Real.sqrt (2 * ε + 2 * r ^ 2) := by
  apply le_of_sq_le_sq
  · change morseNorm n (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
        (p.1 : EuclideanSpace ℝ (Fin k)))) (r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))) ^ 2 ≤
      (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2
    rw [morseNorm_recombine_sq hk (negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
      (p.1 : EuclideanSpace ℝ (Fin k)))) (r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))]
    have h1 : ‖negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
        (p.1 : EuclideanSpace ℝ (Fin k)))‖ ^ 2 = 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by
      have h := negPart_cellMap_norm_sq hk (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
        (p.1 : EuclideanSpace ℝ (Fin k))
      rw [h]
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)]
      rw [p.1.2]
      ring
    have h2 : ‖(r • (p.2 : EuclideanSpace ℝ (Fin (n - k))) : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 =
        r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by
      rw [norm_smul]
      rw [Real.norm_eq_abs]
      rw [mul_pow]
      rw [sq_abs]
    rw [h1, h2]
    have hw : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤ 1 := by
      have hneg : -1 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := by
        linarith [norm_nonneg (p.2 : EuclideanSpace ℝ (Fin (n - k)))]
      exact (sq_le_sq' hneg p.2.2).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
    have hR2 : 2 * ε + 2 * r ^ 2 ≤ (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + 2 * r ^ 2)]
    nlinarith only [hw, sq_nonneg r, hR2]
  · exact Real.sqrt_nonneg _

theorem modelLowerRoundMap_cocore_norm_le {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    (p : CellBoundary k × ClosedCell (n - k)) :
    morseNorm n (modelLowerRoundMap hk ε r δ θ (cocoreModelPoint hk ε r p)) ≤
      Real.sqrt (2 * ε + 2 * r ^ 2) := by
  apply le_of_sq_le_sq
  · rw [morseNorm_sq_eq_negPart_add_posPart hk]
    rw [modelLowerRoundMap_negPart, modelLowerRoundMap_posPart]
    have hsqrt : (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 = 2 * ε + 2 * r ^ 2 :=
      Real.sq_sqrt (by nlinarith only [hε, sq_nonneg r])
    have hneg : ‖negPart hk (cocoreModelPoint hk ε r p)‖ ^ 2 =
        2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by
      dsimp [cocoreModelPoint]
      rw [negPart_recombine]
      rw [negPart_cellMap_norm_sq hk
        (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
        (p.1 : EuclideanSpace ℝ (Fin k))]
      rw [Real.sq_sqrt (by nlinarith only [hε, sq_nonneg (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ : ℝ)])]
      rw [p.1.2]
      ring
    have hpos : ‖posPart hk (cocoreModelPoint hk ε r p)‖ ^ 2 =
        r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by
      dsimp [cocoreModelPoint]
      rw [posPart_recombine]
      rw [norm_smul]
      rw [Real.norm_eq_abs]
      rw [mul_pow, sq_abs]
    have hb1 : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤ 1 := by
      have hnon : 0 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := norm_nonneg _
      simpa using sq_le_sq' (by linarith [hnon]) p.2.2
    have hpos' : ‖modelRoundScale ε r δ θ (‖negPart hk (cocoreModelPoint hk ε r p)‖ ^ 2) •
        posPart hk (cocoreModelPoint hk ε r p)‖ ^ 2 ≤ r ^ 2 := by
      rw [norm_smul]
      rw [Real.norm_eq_abs]
      rw [mul_pow, sq_abs]
      rw [hneg, hpos]
      by_cases hb0 : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 = 0
      · rw [hb0]
        norm_num
        exact sq_nonneg r
      · have hbpos : 0 < ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 :=
          lt_of_le_of_ne (sq_nonneg _) (Ne.symm hb0)
        have ht : 2 * ε < 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by
          have hr2 : 0 < r ^ 2 := lt_trans hδ hδr
          nlinarith only [mul_pos hr2 hbpos]
        have hbound := modelLowerRoundBound_le_smoothCap hδ hθ hδr ht
        have hbound' : modelRoundScale ε r δ θ
            (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) ^ 2 *
              (r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) ≤ r ^ 2 := by
          dsimp [modelLowerRoundBound] at hbound
          have harg : (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) - 2 * ε =
              r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by ring
          rw [harg] at hbound
          have hsmooth : smoothCap ε r δ (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) ≤ r ^ 2 := by
            dsimp [smoothCap]
            have hcoef : (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) - 2 * ε - r ^ 2 ≤ 0 := by
              nlinarith only [hb1]
            have hτ : 0 ≤ Real.smoothTransition
                (((2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) :=
              Real.smoothTransition.nonneg _
            nlinarith only [hcoef, hτ]
          exact le_trans hbound hsmooth
        exact hbound'
    nlinarith only [hneg, hpos', hsqrt, hb1]
  · exact Real.sqrt_nonneg _

theorem cocoreModelPoint_surjective_levelSet {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ)
    (hε : 0 < ε) (hR : 0 ≤ R) (hRε : 2 * ε < R ^ 2)
    (y : MorseModel n) (hy : morseNormalForm hk c y = c - ε) (hnorm : morseNorm n y ≤ R) :
    ∃ p : CellBoundary k × ClosedCell (n - k),
      cocoreModelPoint hk ε (Real.sqrt ((R ^ 2 - 2 * ε) / 2)) p = y := by
  let a : EuclideanSpace ℝ (Fin k) := negPart hk y
  let b : EuclideanSpace ℝ (Fin (n - k)) := posPart hk y
  let r : ℝ := Real.sqrt ((R ^ 2 - 2 * ε) / 2)
  have hnormForm : morseNormalForm hk c y = c + (1 / 2) * (-‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    dsimp [morseNormalForm, a, b]
    congr 1
    rw [show (∑ i : Fin k, - (y (negIdx hk i)) ^ 2) = -(∑ i : Fin k, (y (negIdx hk i)) ^ 2) by
      rw [Finset.sum_neg_distrib]]
    rw [show (∑ i : Fin k, (y (negIdx hk i)) ^ 2) = ‖negPart hk y‖ ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq (negPart hk y)]
      apply Finset.sum_congr rfl
      intro i hi
      change (y (negIdx hk i)) ^ 2 = ((negPart hk y).ofLp i) ^ 2
      rfl]
    rw [show (∑ j : Fin (n - k), (y (posIdx hk j)) ^ 2) = ‖posPart hk y‖ ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq (posPart hk y)]
      apply Finset.sum_congr rfl
      intro j hj
      change (y (posIdx hk j)) ^ 2 = ((posPart hk y).ofLp j) ^ 2
      rfl]
  have hle : morseNorm n y ^ 2 ≤ R ^ 2 := by
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR]
      exact hnorm)
  have hnormSq : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ R ^ 2 := by
    have hle' : ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 ≤ R ^ 2 := by
      rw [morseNorm_sq_eq_negPart_add_posPart hk y] at hle
      exact hle
    simpa [a, b] using hle'
  have hrel : ‖a‖ ^ 2 = ‖b‖ ^ 2 + 2 * ε := by
    rw [hnormForm] at hy
    nlinarith only [hy]
  have hb : ‖b‖ ^ 2 ≤ r ^ 2 := by
    dsimp [r]
    have h1 : 0 ≤ (R ^ 2 - 2 * ε) / 2 := by
      nlinarith only [hRε, sq_nonneg R]
    rw [Real.sq_sqrt h1]
    nlinarith only [hnormSq, hrel]
  have ha0 : ‖a‖ ≠ 0 := by
    have hpos : 0 < ‖a‖ := by
      have hsq : 0 < ‖a‖ ^ 2 := by nlinarith only [hrel, hε, sq_nonneg ‖b‖]
      exact lt_of_le_of_ne (norm_nonneg a) (Ne.symm (sq_pos_iff.mp hsq))
    exact ne_of_gt hpos
  have hpos_a : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
  have hr : 0 < r := by
    dsimp [r]
    exact Real.sqrt_pos.mpr (by nlinarith only [hRε])
  let u : CellBoundary k := ⟨(‖a‖)⁻¹ • a, by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos_a.le)] using
      (inv_mul_cancel₀ ha0)⟩
  let w : ClosedCell (n - k) := ⟨r⁻¹ • b, by
    rw [norm_smul]
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hr))]
    have hb' : ‖b‖ ≤ r := le_of_sq_le_sq hb (le_of_lt hr)
    have hm : r⁻¹ * ‖b‖ ≤ 1 := by
      calc
        r⁻¹ * ‖b‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hb' (inv_nonneg.mpr (le_of_lt hr))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hr)
    simpa using hm⟩
  refine ⟨(u, w), ?_⟩
  change recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖(w : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
      (u : EuclideanSpace ℝ (Fin k)))) (r • (w : EuclideanSpace ℝ (Fin (n - k)))) = y
  have hrw : (r • (w : EuclideanSpace ℝ (Fin (n - k)))) = b := by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]
  have hw : ‖(w : EuclideanSpace ℝ (Fin (n - k)))‖ = r⁻¹ * ‖b‖ := by
    dsimp [w]
    rw [norm_smul]
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hr))]
  have hs : Real.sqrt (2 * ε + r ^ 2 * ‖(w : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) = ‖a‖ := by
    have hsqb : r ^ 2 * (r⁻¹ * ‖b‖) ^ 2 = ‖b‖ ^ 2 := by
      calc
        r ^ 2 * (r⁻¹ * ‖b‖) ^ 2 = (r ^ 2 * r⁻¹ ^ 2) * ‖b‖ ^ 2 := by ring
        _ = ‖b‖ ^ 2 := by
          have hri : r ^ 2 * r⁻¹ ^ 2 = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hr), one_pow]
          rw [hri, one_mul]
    have hsq : 2 * ε + r ^ 2 * ‖(w : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 = ‖a‖ ^ 2 := by
      rw [hw]
      rw [hsqb]
      nlinarith only [hrel]
    rw [hsq]
    exact Real.sqrt_sq (norm_nonneg a)
  have hna : negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖(w : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
      (u : EuclideanSpace ℝ (Fin k))) = a := by
    ext i
    rw [negPart_cellMap_apply]
    rw [hs]
    dsimp [u]
    rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  rw [hna, hrw, ← recombine_decompose hk y]

theorem modelFlow_levelSet_cover {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ)
    (hε : 0 < ε) (hR : 0 ≤ R) (hRε : 2 * ε < R ^ 2)
    (z : MorseModel n)
    (hz : c - ε ≤ morseNormalForm hk c z)
    (hτ : 2 * (morseNormalForm hk c z - (c - ε)) ≤ ‖posPart hk z‖ ^ 2)
    (hnorm : morseNorm n z ≤ R) :
    ∃ p : CellBoundary k × ClosedCell (n - k),
      modelFlow hk (morseNormalForm hk c z - (c - ε)) z =
        cocoreModelPoint hk ε (Real.sqrt ((R ^ 2 - 2 * ε) / 2)) p := by
  let τ : ℝ := morseNormalForm hk c z - (c - ε)
  let w : MorseModel n := modelFlow hk τ z
  have hτ0 : 0 ≤ τ := by
    dsimp [τ]
    linarith
  have hτ' : τ ≤ ‖posPart hk z‖ ^ 2 / 2 := by
    dsimp [τ]
    nlinarith only [hτ]
  have hwf : morseNormalForm hk c w = c - ε := by
    dsimp [w]
    rw [modelFlow_f_sub hk c τ z hτ0 hτ']
    dsimp [τ]
    ring
  have hwnorm : morseNorm n w ≤ R := by
    dsimp [w]
    exact le_trans (modelFlow_norm_le hk τ z hτ0 hτ') hnorm
  rcases cocoreModelPoint_surjective_levelSet hk c ε R hε hR hRε w hwf hwnorm with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  simpa [w] using hp.symm

theorem modelHandle_meets_sublevel_eq_cocoreAttachingRange {n k : ℕ} (hk : k ≤ n)
    (c ε r : ℝ) (hε : 0 < ε) (hr : r ≠ 0) :
    modelHandle hk ε r ∩ sublevel (morseNormalForm hk c) (c - ε) =
      Set.range (fun p : CellBoundary k × ClosedCell (n - k) => cocoreModelPoint hk ε r p) := by
  rw [modelHandle_meets_lower_sublevel hk c ε r hε hr]
  ext y
  constructor
  · intro hy
    rcases hy with ⟨p, hp⟩
    exact ⟨p, by simpa [cocoreModelPoint, modelHandleMap_attachingRegion] using hp⟩
  · intro hy
    rcases hy with ⟨p, hp⟩
    exact ⟨p, by simpa [cocoreModelPoint, modelHandleMap_attachingRegion] using hp⟩

theorem negPart_cocoreModelPoint {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (p : CellBoundary k × ClosedCell (n - k)) :
    negPart hk (cocoreModelPoint hk ε r p) =
      negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
        (p.1 : EuclideanSpace ℝ (Fin k))) := by
  dsimp [cocoreModelPoint]
  rw [negPart_recombine]

theorem posPart_cocoreModelPoint {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (p : CellBoundary k × ClosedCell (n - k)) :
    posPart hk (cocoreModelPoint hk ε r p) = r • (p.2 : EuclideanSpace ℝ (Fin (n - k))) := by
  dsimp [cocoreModelPoint]
  rw [posPart_recombine]

theorem morseNormalForm_cocoreModelPoint {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    (hε : 0 ≤ ε) (p : CellBoundary k × ClosedCell (n - k)) :
    morseNormalForm hk c (cocoreModelPoint hk ε r p) = c - ε := by
  dsimp [cocoreModelPoint]
  rw [← modelHandleMap_attachingRegion hk ε r p.1 p.2]
  exact modelHandleMap_f_boundary hk c ε r hε p.1 p.2

theorem modelFlow_levelSet_collar_cover {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ)
    (hε : 0 < ε) (hR : 0 ≤ R) (hRε : 2 * ε < R ^ 2)
    (z : MorseModel n)
    (hz : c - ε ≤ morseNormalForm hk c z)
    (hτ : 2 * (morseNormalForm hk c z - (c - ε)) < ‖posPart hk z‖ ^ 2)
    (hnorm : morseNorm n z ≤ R) :
    ∃ p : CellBoundary k × ClosedCell (n - k),
      z = modelFlow hk (-(morseNormalForm hk c z - (c - ε)))
        (cocoreModelPoint hk ε (Real.sqrt ((R ^ 2 - 2 * ε) / 2)) p) := by
  let τ : ℝ := morseNormalForm hk c z - (c - ε)
  have hτ0 : 0 ≤ τ := by
    dsimp [τ]
    linarith
  have hτle : 2 * (morseNormalForm hk c z - (c - ε)) ≤ ‖posPart hk z‖ ^ 2 := by
    nlinarith only [hτ]
  rcases modelFlow_levelSet_cover hk c ε R hε hR hRε z hz hτle hnorm with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  have hrev : modelFlow hk (-τ) (modelFlow hk τ z) = z := modelFlow_rev hk τ z hτ0 hτ
  have hflow : modelFlow hk (-τ) (modelFlow hk τ z) =
      modelFlow hk (-τ) (cocoreModelPoint hk ε (Real.sqrt ((R ^ 2 - 2 * ε) / 2)) p) := by
    exact congrArg (fun w : MorseModel n => modelFlow hk (-τ) w) hp
  simpa [τ] using (hflow.symm.trans hrev).symm

noncomputable def modelHandleCollarMap {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (p : CellBoundary k × ClosedCell (n - k)) (s : ℝ) : MorseModel n :=
  modelFlow hk (-s) (cocoreModelPoint hk ε r p)

theorem modelHandleCollarMap_negPart {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (p : CellBoundary k × ClosedCell (n - k)) (s : ℝ) :
    negPart hk (modelHandleCollarMap hk ε r p s) = negPart hk (cocoreModelPoint hk ε r p) := by
  dsimp [modelHandleCollarMap]
  rw [modelFlow_negPart]

theorem modelHandleCollarMap_posPart {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (p : CellBoundary k × ClosedCell (n - k)) (s : ℝ) :
    posPart hk (modelHandleCollarMap hk ε r p s) =
      (Real.sqrt (1 + 2 * s / ‖posPart hk (cocoreModelPoint hk ε r p)‖ ^ 2)) •
        posPart hk (cocoreModelPoint hk ε r p) := by
  dsimp [modelHandleCollarMap]
  rw [modelFlow_posPart]
  congr 1
  ring_nf

theorem modelHandleCollarMap_f_value {n k : ℕ} (hk : k ≤ n) (c ε r s : ℝ)
    (p : CellBoundary k × ClosedCell (n - k)) (hε : 0 ≤ ε) (hs0 : 0 ≤ s) (hr : r ≠ 0)
    (hw : 0 < ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) :
    morseNormalForm hk c (modelHandleCollarMap hk ε r p s) = c - ε + s := by
  dsimp [modelHandleCollarMap]
  rw [modelFlow_f_add hk c s (cocoreModelPoint hk ε r p) hs0]
  · rw [morseNormalForm_cocoreModelPoint hk c ε r hε p]
  · rw [posPart_cocoreModelPoint]
    rw [norm_smul]
    rw [Real.norm_eq_abs]
    exact mul_pos (abs_pos.mpr hr) (by positivity)

theorem modelHandleCollarMap_posPart_norm_sq {n k : ℕ} (hk : k ≤ n) (ε r s : ℝ)
    (p : CellBoundary k × ClosedCell (n - k)) (hs0 : 0 ≤ s) (hr : r ≠ 0)
    (hw : 0 < ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) :
    ‖posPart hk (modelHandleCollarMap hk ε r p s)‖ ^ 2 =
      r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 + 2 * s := by
  dsimp [modelHandleCollarMap]
  rw [modelFlow_up_posPart_norm_sq hk s (cocoreModelPoint hk ε r p) hs0]
  · rw [posPart_cocoreModelPoint]
    rw [norm_smul]
    rw [Real.norm_eq_abs]
    rw [mul_pow]
    rw [sq_abs]
  · rw [posPart_cocoreModelPoint]
    rw [norm_smul]
    rw [Real.norm_eq_abs]
    exact mul_pos (abs_pos.mpr hr) (by positivity)

theorem modelHandleCollarMap_mem_sublevel {n k : ℕ} (hk : k ≤ n) (c ε r s b : ℝ)
    (p : CellBoundary k × ClosedCell (n - k)) (hε : 0 ≤ ε) (hs0 : 0 ≤ s) (hs1 : s ≤ r ^ 2 / 2)
    (hb : c - ε + r ^ 2 / 2 ≤ b) (hr : r ≠ 0)
    (hw : 0 < ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) :
    modelHandleCollarMap hk ε r p s ∈ sublevel (morseNormalForm hk c) b := by
  change morseNormalForm hk c (modelHandleCollarMap hk ε r p s) ≤ b
  rw [modelHandleCollarMap_f_value hk c ε r s p hε hs0 hr hw]
  nlinarith only [hs1, hb]

theorem modelHandleCollarMap_mem_lower_iff {n k : ℕ} (hk : k ≤ n) (c ε r s : ℝ)
    (p : CellBoundary k × ClosedCell (n - k)) (hε : 0 ≤ ε) (hs0 : 0 ≤ s)
    (hr : r ≠ 0) (hw : 0 < ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) :
    modelHandleCollarMap hk ε r p s ∈ sublevel (morseNormalForm hk c) (c - ε) ↔ s = 0 := by
  constructor
  · intro hq
    have hval := modelHandleCollarMap_f_value hk c ε r s p hε hs0 hr hw
    change morseNormalForm hk c (modelHandleCollarMap hk ε r p s) ≤ c - ε at hq
    rw [hval] at hq
    nlinarith only [hs0, hq]
  · intro hs
    change morseNormalForm hk c (modelHandleCollarMap hk ε r p s) ≤ c - ε
    rw [modelHandleCollarMap_f_value hk c ε r s p hε hs0 hr hw, hs]
    norm_num

theorem modelHandleCollarMap_attachingRegion {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (p : CellBoundary k × ClosedCell (n - k)) :
    modelHandleCollarMap hk ε r p 0 = cocoreModelPoint hk ε r p := by
  dsimp [modelHandleCollarMap]
  norm_num
  rw [modelFlow_zero]

noncomputable def cocoreAttachingEmbedding {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R) :
    CellBoundary k × ClosedCell (n - k) → LevelSetSpace f (c - ε) :=
  fun p =>
    let y : MorseModel n := cocoreModelPoint hk ε r p
    ⟨data.χ y, by
      have hnormb : morseNorm n y ≤ data.R := by
        exact le_trans (cocoreModelPoint_norm_le hk ε r (le_of_lt hε) p) hεr
      change f (data.χ y) = c - ε
      rw [data.normalForm_on y hnormb]
      change morseNormalForm hk c (cocoreModelPoint hk ε r p) = c - ε
      dsimp [cocoreModelPoint]
      have hrecomb := morseNormalForm_recombine hk c (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
        (p.1 : EuclideanSpace ℝ (Fin k)) (r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))
      rw [hrecomb]
      have hsq : (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) ^ 2 =
          2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)]
      have hnorm2 : ‖(r • (p.2 : EuclideanSpace ℝ (Fin (n - k))) : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 =
          r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by
        rw [norm_smul]
        rw [Real.norm_eq_abs]
        rw [mul_pow]
        rw [sq_abs]
      rw [hsq, hnorm2, p.1.2]
      ring_nf⟩

theorem cocoreModelPoint_core_eq {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (b : CellBoundary k) :
    cocoreModelPoint hk ε r (b, (⟨(0 : EuclideanSpace ℝ (Fin (n - k))), by simp⟩ : ClosedCell (n - k))) =
      cellMap (Real.sqrt (2 * ε)) (b : EuclideanSpace ℝ (Fin k)) := by
  dsimp [cocoreModelPoint]
  have hsqrt : Real.sqrt (2 * ε + r ^ 2 * ‖(0 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) =
      Real.sqrt (2 * ε) := by
    simp
  rw [hsqrt]
  rw [smul_zero]
  have hz : (0 : EuclideanSpace ℝ (Fin (n - k))) =
      posPart hk (cellMap (Real.sqrt (2 * ε)) (b : EuclideanSpace ℝ (Fin k))) := by
    ext i
    change 0 = cellMap (Real.sqrt (2 * ε)) (b : EuclideanSpace ℝ (Fin k)) (posIdx hk i)
    exact (cellMap_posIdx hk (Real.sqrt (2 * ε)) (b : EuclideanSpace ℝ (Fin k)) i).symm
  rw [hz]
  exact recombine_decompose hk (cellMap (Real.sqrt (2 * ε)) (b : EuclideanSpace ℝ (Fin k)))

theorem cocoreAttachingEmbedding_value {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (p : CellBoundary k × ClosedCell (n - k)) :
    f ((cocoreAttachingEmbedding hk c ε r data hε hεr p).1) = c - ε := by
  exact (cocoreAttachingEmbedding hk c ε r data hε hεr p).2

theorem contMDiff_cocoreAttachingEmbedding {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    [NeZero k] [NeZero (m + 1 - k)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin ((m + 1 - k - 1) + 1))) _ _
      (ModelProd (EuclideanSpace ℝ (Fin (k - 1))) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) _
      ((𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      (AttachingRegion k (m + 1 - k)) _ (attachingRegionChartedSpace k (m + 1 - k))
      (MorseModel m) _ _ (MorseModel m) _
      (𝓘(ℝ, MorseModel m)) (LevelSetSpace f (c - ε)) _
      (manifoldLevelSetChartedSpace I f (c - ε) hf hreg)
      (⊤ : ℕ∞)
      (cocoreAttachingEmbedding hk c ε r data hε hεr) := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (k - 1))) (CellBoundary k) :=
    cellBoundaryChartedSpace k
  let _ : ChartedSpace (EuclideanHalfSpace ((m + 1 - k - 1) + 1)) (ClosedCell (m + 1 - k)) :=
    closedCellChartedSpace (m + 1 - k)
  let _ : ChartedSpace (EuclideanHalfSpace ((m + 1 - k - 1) + 1)) (ClosedCell ((m + 1 - k - 1) + 1)) :=
    closedCellChartedSpaceSucc (m + 1 - k - 1)
  let _ : IsManifold (𝓡 (k - 1)) (⊤ : ℕ∞) (CellBoundary k) := cellBoundaryIsManifold k
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)) (⊤ : ℕ∞)
      (ClosedCell ((m + 1 - k - 1) + 1)) := closedCellIsManifold (m + 1 - k - 1)
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)) (⊤ : ℕ∞)
      (ClosedCell (m + 1 - k)) :=
    isManifoldOfHomeomorph (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1))
      (closedCellReindexHomeo (m + 1 - k))
  let _ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin (k - 1)))
      (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) (AttachingRegion k (m + 1 - k)) :=
    attachingRegionChartedSpace k (m + 1 - k)
  let _ : ChartedSpace (MorseModel m) (LevelSetSpace f (c - ε)) :=
    manifoldLevelSetChartedSpace I f (c - ε) hf hreg
  let Iatt : ModelWithCorners ℝ
      (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin ((m + 1 - k - 1) + 1)))
      (ModelProd (EuclideanSpace ℝ (Fin (k - 1))) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) :=
    (𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1))
  let _ : IsManifold Iatt (⊤ : ℕ∞) (AttachingRegion k (m + 1 - k)) :=
    attachingRegionIsManifold k (m + 1 - k)
  have hrecomb : ContMDiff Iatt (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) =>
        cocoreModelPoint hk ε r p) := by
    simpa [Iatt, cocoreModelPoint] using (attachingRegionContMDiff_of
      (F := fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1 - k)) =>
        recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖q.2‖ ^ 2)) q.1)) (r • q.2))
      (recombine_contDiff_cocore hk r ε hε))
  have hrecombOn : ContMDiffOn Iatt (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) => cocoreModelPoint hk ε r p) Set.univ := by
    rw [contMDiffOn_univ]
    exact hrecomb
  have hball : ∀ p : AttachingRegion k (m + 1 - k),
      cocoreModelPoint hk ε r p ∈ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    intro p
    have hlt : ‖cocoreModelPoint hk ε r p‖ < data.smoothRadius :=
      lt_of_le_of_lt (morseNorm_piNorm_le (cocoreModelPoint hk ε r p))
        (lt_of_le_of_lt (cocoreModelPoint_norm_le hk ε r (le_of_lt hε) p) hεr')
    simpa [Metric.mem_ball, dist_eq_norm] using hlt
  have hχ : ContMDiffOn Iatt I (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) => data.χ (cocoreModelPoint hk ε r p)) Set.univ := by
    refine data.contMDiffOn.comp hrecombOn ?_
    intro p hp
    exact hball p
  have hχ' : ContMDiff Iatt I (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) => data.χ (cocoreModelPoint hk ε r p)) := by
    rw [← contMDiffOn_univ]
    exact hχ
  have hFa : ∀ p : AttachingRegion k (m + 1 - k),
      f (data.χ (cocoreModelPoint hk ε r p)) = c - ε := by
    intro p
    simpa [cocoreAttachingEmbedding, cocoreModelPoint] using
      (cocoreAttachingEmbedding_value hk c ε r data hε hεr p)
  have hfac : ContMDiff Iatt (𝓘(ℝ, MorseModel m)) (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) =>
        (⟨data.χ (cocoreModelPoint hk ε r p), hFa p⟩ : LevelSetSpace f (c - ε))) :=
    contMDiff_levelSet_factor I f (c - ε) hf hreg
      (IX := Iatt) (F := fun p : AttachingRegion k (m + 1 - k) => data.χ (cocoreModelPoint hk ε r p))
      (hF := hχ') (hFa := hFa)
  refine hfac.congr ?_
  intro p
  apply Subtype.ext
  rfl

theorem cocoreAttachingEmbedding_injective {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R) :
    Function.Injective (cocoreAttachingEmbedding hk c ε r data hε hεr) := by
  intro p q h
  have hχ : data.χ (cocoreModelPoint hk ε r p) = data.χ (cocoreModelPoint hk ε r q) := by
    have hz := congrArg (fun z : LevelSetSpace f (c - ε) => z.1) h
    simpa [cocoreAttachingEmbedding, cocoreModelPoint] using hz
  have hnormb : ∀ x : CellBoundary k × ClosedCell (n - k),
      morseNorm n (cocoreModelPoint hk ε r x) ≤ data.R := by
    intro x
    exact le_trans (cocoreModelPoint_norm_le hk ε r (le_of_lt hε) x) hεr
  have hsrc_p : cocoreModelPoint hk ε r p ∈ data.χ.source :=
    data.closedBall_subset_source (cocoreModelPoint hk ε r p) (hnormb p)
  have hsrc_q : cocoreModelPoint hk ε r q ∈ data.χ.source :=
    data.closedBall_subset_source (cocoreModelPoint hk ε r q) (hnormb q)
  have hy : cocoreModelPoint hk ε r p = cocoreModelPoint hk ε r q :=
    data.χ.injOn hsrc_p hsrc_q hχ
  exact (recombine_cellMap_cocore_injective hk ε r hε hr) hy

theorem isClosedEmbedding_cocoreAttachingEmbedding {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    [NeZero k] [NeZero (m + 1 - k)] :
    Topology.IsClosedEmbedding (cocoreAttachingEmbedding hk c ε r data hε hεr) := by
  let _ : ChartedSpace (MorseModel m) (LevelSetSpace f (c - ε)) :=
    manifoldLevelSetChartedSpace I f (c - ε) hf hreg
  exact (contMDiff_cocoreAttachingEmbedding hk c ε r data hε hεr hεr' hf hreg).continuous.isClosedEmbedding
    (cocoreAttachingEmbedding_injective hk c ε r data hε hr hεr)

noncomputable def handleCollarMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (v : (x : M) → TangentSpace I x)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v) :
    AttachingRegion k (m + 1 - k) × Set.Icc (0 : ℝ) 1 → M :=
  fun q =>
    curveAt v hcomplete (cocoreAttachingEmbedding hk c ε r data hε hεr q.1).1
      (-(r ^ 2 * (1 - (q.2 : ℝ)) / 2))

theorem handleCollarMap_value {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
    {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hδ : r ^ 2 / 2 < δ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (v : (x : M) → TangentSpace I x)
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε) (c + δ),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v)
    (q : AttachingRegion k (m + 1 - k) × Set.Icc (0 : ℝ) 1) :
    f (handleCollarMap hk c ε r data hε hεr v hcomplete q) =
      c - ε + r ^ 2 * (1 - (q.2 : ℝ)) / 2 := by
  let s : ℝ := r ^ 2 * (1 - (q.2 : ℝ)) / 2
  let x : M := (cocoreAttachingEmbedding hk c ε r data hε hεr q.1).1
  have hs0 : 0 ≤ s := by
    dsimp [s]
    have h1 : 0 ≤ 1 - (q.2 : ℝ) := sub_nonneg.mpr q.2.property.2
    exact div_nonneg (mul_nonneg (sq_nonneg r) h1) (by norm_num)
  have hx : f x = c - ε := cocoreAttachingEmbedding_value hk c ε r data hε hεr q.1
  have hstay : ∀ t ∈ Set.Icc (0 : ℝ) s,
      curveAt v hcomplete x (-t) ∈ f ⁻¹' Set.Icc (c - ε) (c + δ) := by
    intro t ht
    have hrb := f_rate_bounds_of_integralCurve_back f hf v hrate
      (hγ := curveAt_integralCurve v hcomplete x) (t := t) ht.1
    have hlo : c - ε ≤ f (curveAt v hcomplete x (-t)) := by
      have hb := hrb.1
      simpa [curveAt_zero v hcomplete x, hx] using hb
    have hhi : f (curveAt v hcomplete x (-t)) ≤ c + δ := by
      have hb := hrb.2
      have hb' : f (curveAt v hcomplete x (-t)) ≤ f x + t := by
        simpa [curveAt_zero v hcomplete x] using hb
      have htle : t ≤ s := ht.2
      have hsle : c - ε + s ≤ c + δ := by
        have hs : s ≤ r ^ 2 / 2 := by
          dsimp [s]
          have h1 : 0 ≤ 1 - (q.2 : ℝ) := sub_nonneg.mpr q.2.property.2
          have h1' : 0 ≤ (q.2 : ℝ) := q.2.property.1
          nlinarith only [sq_nonneg r, h1, h1']
        nlinarith only [hδ, hs, hε]
      nlinarith only [hx, hb', htle, hsle]
    change c - ε ≤ f (curveAt v hcomplete x (-t)) ∧ f (curveAt v hcomplete x (-t)) ≤ c + δ
    exact ⟨hlo, hhi⟩
  have hEq := f_add_of_integralCurve_back f hf v hdfOn
    (hγ := curveAt_integralCurve v hcomplete x) (t := s) hs0 hstay
  change f (curveAt v hcomplete x (-s)) = c - ε + r ^ 2 * (1 - (q.2 : ℝ)) / 2
  rw [hEq]
  rw [curveAt_zero v hcomplete x, hx]

theorem contMDiff_handleCollarMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R) (hRltR' : data.R < data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v)
    [NeZero k] [NeZero (m + 1 - k)] :
    @ContMDiff ℝ _
      ((EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin ((m + 1 - k - 1) + 1))) ×
        EuclideanSpace ℝ (Fin 1)) _ _
      (ModelProd (ModelProd (EuclideanSpace ℝ (Fin (k - 1)))
        (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) (EuclideanHalfSpace 1)) _
      (((𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1))).prod
        (modelWithCornersEuclideanHalfSpace 1))
      (AttachingRegion k (m + 1 - k) × Set.Icc (0 : ℝ) 1) _
      (prodChartedSpace (ModelProd (EuclideanSpace ℝ (Fin (k - 1)))
        (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) (AttachingRegion k (m + 1 - k))
        (EuclideanHalfSpace 1) (Set.Icc (0 : ℝ) 1))
      (MorseModel (m + 1)) _ _ H _
      I M _ _
      (⊤ : ℕ∞)
      (handleCollarMap hk c ε r data hε hεr v hcomplete) := by
  classical
  let _ : ChartedSpace (MorseModel m) (LevelSetSpace f (c - ε)) :=
    manifoldLevelSetChartedSpace I f (c - ε) hf hreg
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (k - 1))) (CellBoundary k) :=
    cellBoundaryChartedSpace k
  let _ : ChartedSpace (EuclideanHalfSpace ((m + 1 - k - 1) + 1)) (ClosedCell (m + 1 - k)) :=
    closedCellChartedSpace (m + 1 - k)
  let _ : ChartedSpace (EuclideanHalfSpace ((m + 1 - k - 1) + 1)) (ClosedCell ((m + 1 - k - 1) + 1)) :=
    closedCellChartedSpaceSucc (m + 1 - k - 1)
  let _ : IsManifold (𝓡 (k - 1)) (⊤ : ℕ∞) (CellBoundary k) := cellBoundaryIsManifold k
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)) (⊤ : ℕ∞)
      (ClosedCell ((m + 1 - k - 1) + 1)) := closedCellIsManifold (m + 1 - k - 1)
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)) (⊤ : ℕ∞)
      (ClosedCell (m + 1 - k)) :=
    isManifoldOfHomeomorph (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1))
      (closedCellReindexHomeo (m + 1 - k))
  let Iatt : ModelWithCorners ℝ
      (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin ((m + 1 - k - 1) + 1)))
      (ModelProd (EuclideanSpace ℝ (Fin (k - 1))) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) :=
    (𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1))
  let _ : IsManifold Iatt (⊤ : ℕ∞) (AttachingRegion k (m + 1 - k)) :=
    attachingRegionIsManifold k (m + 1 - k)
  have hφ : ContMDiff Iatt I (⊤ : ℕ∞) (fun p : AttachingRegion k (m + 1 - k) =>
      (cocoreAttachingEmbedding hk c ε r data hε hεr p).1) := by
    have hφ' : ContMDiff Iatt (𝓘(ℝ, MorseModel m)) (⊤ : ℕ∞)
        (cocoreAttachingEmbedding hk c ε r data hε hεr) := by
      simpa [Iatt] using (contMDiff_cocoreAttachingEmbedding hk c ε r data hε hεr
        (lt_of_le_of_lt hεr hRltR') hf hreg)
    have hinc : ContMDiff (𝓘(ℝ, MorseModel m)) I (⊤ : ℕ∞)
        (fun x : LevelSetSpace f (c - ε) => x.1) :=
      contMDiff_levelSetInclusion I f (c - ε) hf hreg
    exact hinc.comp hφ'
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ => -(r ^ 2 * (1 - z) / 2)) := by
    fun_prop
  have hcoe : ContMDiff (𝓡∂ 1) (𝓘(ℝ, ℝ)) (⊤ : ℕ∞)
      (fun z : Set.Icc (0 : ℝ) 1 => (z : ℝ)) :=
    contMDiff_subtypeVal_Icc (x := 0) (y := 1) (n := (⊤ : ℕ∞))
  have hsnd : ContMDiff (Iatt.prod (𝓡∂ 1)) (𝓡∂ 1) (⊤ : ℕ∞)
      (fun q : AttachingRegion k (m + 1 - k) × Set.Icc (0 : ℝ) 1 => q.2) :=
    contMDiff_snd (I := Iatt) (J := 𝓡∂ 1) (n := (⊤ : ℕ∞))
  have hT : ContMDiff (Iatt.prod (𝓡∂ 1)) (𝓘(ℝ, ℝ)) (⊤ : ℕ∞)
      (fun q : AttachingRegion k (m + 1 - k) × Set.Icc (0 : ℝ) 1 =>
        -(r ^ 2 * (1 - (q.2 : ℝ)) / 2)) :=
    (contMDiff_iff_contDiff.mpr hlin).comp (hcoe.comp hsnd)
  have hfst : ContMDiff (Iatt.prod (𝓡∂ 1)) Iatt (⊤ : ℕ∞)
      (fun q : AttachingRegion k (m + 1 - k) × Set.Icc (0 : ℝ) 1 => q.1) :=
    contMDiff_fst (I := Iatt) (J := 𝓡∂ 1) (n := (⊤ : ℕ∞))
  have hφ1 : ContMDiff (Iatt.prod (𝓡∂ 1)) I (⊤ : ℕ∞)
      (fun q : AttachingRegion k (m + 1 - k) × Set.Icc (0 : ℝ) 1 =>
        (cocoreAttachingEmbedding hk c ε r data hε hεr q.1).1) :=
    hφ.comp hfst
  have hpair : ContMDiff (Iatt.prod (𝓡∂ 1)) ((𝓘(ℝ, ℝ)).prod I) (⊤ : ℕ∞)
      (fun q : AttachingRegion k (m + 1 - k) × Set.Icc (0 : ℝ) 1 =>
        (-(r ^ 2 * (1 - (q.2 : ℝ)) / 2),
          (cocoreAttachingEmbedding hk c ε r data hε hεr q.1).1)) :=
    ContMDiff.prodMk hT hφ1
  have hflow0 : ContMDiff ((𝓘(ℝ, ℝ)).prod I) I (⊤ : ℕ∞)
      (fun q : ℝ × M => curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) q.2 q.1) :=
    contMDiff_globalFlow_joint_of_compactSupport (E := MorseModel (m + 1)) (I := I)
      (v := v) (hv := hv) (hsupp := hsupp)
  have hflow : ContMDiff ((𝓘(ℝ, ℝ)).prod I) I (⊤ : ℕ∞)
      (fun q : ℝ × M => curveAt v hcomplete q.2 q.1) := by
    refine hflow0.congr ?_
    intro q
    exact curveAt_hcomplete_irrel (E := MorseModel (m + 1)) (I := I) v
      (hv := (hv.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by
        exact_mod_cast (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞)))))
      (exists_globalIntegralCurve_of_compactSupport v hv hsupp) hcomplete q.2 q.1
  have hmain : ContMDiff (Iatt.prod (𝓡∂ 1)) I (⊤ : ℕ∞)
      (fun q : AttachingRegion k (m + 1 - k) × Set.Icc (0 : ℝ) 1 =>
        curveAt v hcomplete (cocoreAttachingEmbedding hk c ε r data hε hεr q.1).1
          (-(r ^ 2 * (1 - (q.2 : ℝ)) / 2))) :=
    hflow.comp hpair
  refine hmain.congr ?_
  intro q
  rfl

theorem handleCollarMap_injective {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hδ : r ^ 2 / 2 < δ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε) (c + δ),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v) :
    Function.Injective (handleCollarMap hk c ε r data hε hεr v hcomplete) := by
  intro q q' h
  let s : ℝ := r ^ 2 * (1 - (q.2 : ℝ)) / 2
  let s' : ℝ := r ^ 2 * (1 - (q'.2 : ℝ)) / 2
  let x : M := (cocoreAttachingEmbedding hk c ε r data hε hεr q.1).1
  let x' : M := (cocoreAttachingEmbedding hk c ε r data hε hεr q'.1).1
  have hs0 : 0 ≤ s := by
    dsimp [s]
    have h1 : 0 ≤ 1 - (q.2 : ℝ) := sub_nonneg.mpr q.2.property.2
    exact div_nonneg (mul_nonneg (sq_nonneg r) h1) (by norm_num)
  have hs0' : 0 ≤ s' := by
    dsimp [s']
    have h1 : 0 ≤ 1 - (q'.2 : ℝ) := sub_nonneg.mpr q'.2.property.2
    exact div_nonneg (mul_nonneg (sq_nonneg r) h1) (by norm_num)
  have hfz : f (curveAt v hcomplete x (-s)) = c - ε + s := by
    have hval := handleCollarMap_value hk c ε r δ data hε hεr hδ hf v hdfOn hrate hcomplete q
    change f (curveAt v hcomplete (cocoreAttachingEmbedding hk c ε r data hε hεr q.1).1
        (-(r ^ 2 * (1 - (q.2 : ℝ)) / 2))) = c - ε + r ^ 2 * (1 - (q.2 : ℝ)) / 2 at hval
    dsimp [x, s] at hval ⊢
    exact hval
  have hfz' : f (curveAt v hcomplete x' (-s')) = c - ε + s' := by
    have hval := handleCollarMap_value hk c ε r δ data hε hεr hδ hf v hdfOn hrate hcomplete q'
    change f (curveAt v hcomplete (cocoreAttachingEmbedding hk c ε r data hε hεr q'.1).1
        (-(r ^ 2 * (1 - (q'.2 : ℝ)) / 2))) = c - ε + r ^ 2 * (1 - (q'.2 : ℝ)) / 2 at hval
    dsimp [x', s'] at hval ⊢
    exact hval
  have hcong := congrArg f h
  have hcong' : f (curveAt v hcomplete x (-s)) = f (curveAt v hcomplete x' (-s')) := by
    change f (handleCollarMap hk c ε r data hε hεr v hcomplete q) =
      f (handleCollarMap hk c ε r data hε hεr v hcomplete q') at hcong
    exact hcong
  have hq : (q.2 : ℝ) = (q'.2 : ℝ) := by
    rw [hfz, hfz'] at hcong'
    have hcancel : r ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hr) (by norm_num)
    have hmul : (r ^ 2 / 2) * (1 - (q.2 : ℝ)) = (r ^ 2 / 2) * (1 - (q'.2 : ℝ)) := by
      dsimp [s, s'] at hcong'
      nlinarith only [hcong']
    have hsub : 1 - (q.2 : ℝ) = 1 - (q'.2 : ℝ) := mul_left_cancel₀ hcancel hmul
    linarith
  have hfs : s = s' := by
    dsimp [s, s']
    rw [hq]
  have hv1 : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (1 : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)) :=
    hv.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by
      exact_mod_cast (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hback : curveAt v hcomplete (curveAt v hcomplete x (-s)) s = x := by
    have h1 := curveAt_add v hv1 hcomplete x (-s) s
    rw [show (-s) + s = 0 by ring, curveAt_zero v hcomplete x] at h1
    exact h1.symm
  have hback' : curveAt v hcomplete (curveAt v hcomplete x' (-s')) s' = x' := by
    have h1 := curveAt_add v hv1 hcomplete x' (-s') s'
    rw [show (-s') + s' = 0 by ring, curveAt_zero v hcomplete x'] at h1
    exact h1.symm
  have hx : x = x' := by
    have hc := congrArg (fun z : M => curveAt v hcomplete z s) h
    have hc' : curveAt v hcomplete (curveAt v hcomplete x (-s)) s =
        curveAt v hcomplete (curveAt v hcomplete x' (-s')) s := by
      change curveAt v hcomplete (handleCollarMap hk c ε r data hε hεr v hcomplete q) s =
        curveAt v hcomplete (handleCollarMap hk c ε r data hε hεr v hcomplete q') s at hc
      exact hc
    have hback'' : curveAt v hcomplete (curveAt v hcomplete x' (-s)) s = x' := by
      simpa [hfs.symm] using hback'
    rw [hback] at hc'
    rw [← hfs] at hc'
    rw [hback''] at hc'
    exact hc'
  apply Prod.ext
  · have hφ : (cocoreAttachingEmbedding hk c ε r data hε hεr q.1) =
        (cocoreAttachingEmbedding hk c ε r data hε hεr q'.1) := by
      apply Subtype.ext
      change x = x'
      exact hx
    exact cocoreAttachingEmbedding_injective hk c ε r data hε hr hεr hφ
  · apply Subtype.ext
    exact hq

theorem handleCollarMap_attachingRegion {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (v : (x : M) → TangentSpace I x)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v)
    (p : AttachingRegion k (m + 1 - k)) :
    handleCollarMap hk c ε r data hε hεr v hcomplete (p, (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) =
      (cocoreAttachingEmbedding hk c ε r data hε hεr p).1 := by
  simp [handleCollarMap, curveAt_zero v hcomplete]

theorem handleCollarMap_mem_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
    {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hδ : r ^ 2 / 2 < δ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (v : (x : M) → TangentSpace I x)
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε) (c + δ),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v)
    (q : AttachingRegion k (m + 1 - k) × Set.Icc (0 : ℝ) 1)
    (hρ : (q.2 : ℝ) < 1) :
    handleCollarMap hk c ε r data hε hεr v hcomplete q ∉ sublevel f (c - ε) := by
  intro hq
  have hval := handleCollarMap_value hk c ε r δ data hε hεr hδ hf v hdfOn hrate hcomplete q
  change f (handleCollarMap hk c ε r data hε hεr v hcomplete q) ≤ c - ε at hq
  rw [hval] at hq
  have hpos : 0 < r ^ 2 * (1 - (q.2 : ℝ)) / 2 := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    have h1 : 0 < 1 - (q.2 : ℝ) := sub_pos.mpr hρ
    positivity
  nlinarith

theorem handleCollarMap_mem_sublevel {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
    {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hδ : r ^ 2 / 2 < δ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (v : (x : M) → TangentSpace I x)
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε) (c + δ),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v)
    (b : ℝ) (hb : c - ε + r ^ 2 / 2 ≤ b)
    (q : AttachingRegion k (m + 1 - k) × Set.Icc (0 : ℝ) 1) :
    handleCollarMap hk c ε r data hε hεr v hcomplete q ∈ sublevel f b := by
  have hval := handleCollarMap_value hk c ε r δ data hε hεr hδ hf v hdfOn hrate hcomplete q
  change f (handleCollarMap hk c ε r data hε hεr v hcomplete q) ≤ b
  rw [hval]
  have hs : r ^ 2 * (1 - (q.2 : ℝ)) / 2 ≤ r ^ 2 / 2 := by
    have h1 : 0 ≤ 1 - (q.2 : ℝ) := sub_nonneg.mpr q.2.property.2
    have h1' : 0 ≤ (q.2 : ℝ) := q.2.property.1
    nlinarith only [sq_nonneg r, h1, h1']
  nlinarith only [hb, hs]

theorem handleCollarMap_mem_lower_iff {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
    {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hδ : r ^ 2 / 2 < δ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (v : (x : M) → TangentSpace I x)
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε) (c + δ),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v)
    (q : AttachingRegion k (m + 1 - k) × Set.Icc (0 : ℝ) 1) :
    handleCollarMap hk c ε r data hε hεr v hcomplete q ∈ sublevel f (c - ε) ↔
      (q.2 : ℝ) = 1 := by
  constructor
  · intro hq
    have hval := handleCollarMap_value hk c ε r δ data hε hεr hδ hf v hdfOn hrate hcomplete q
    change f (handleCollarMap hk c ε r data hε hεr v hcomplete q) ≤ c - ε at hq
    rw [hval] at hq
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    have hle : 1 - (q.2 : ℝ) ≤ 0 := by
      have h0 : r ^ 2 * (1 - (q.2 : ℝ)) / 2 ≤ 0 := by nlinarith
      nlinarith
    have hge : 1 ≤ (q.2 : ℝ) := by nlinarith
    exact le_antisymm q.2.property.2 hge
  · intro hρ
    have hval := handleCollarMap_value hk c ε r δ data hε hεr hδ hf v hdfOn hrate hcomplete q
    change f (handleCollarMap hk c ε r data hε hεr v hcomplete q) ≤ c - ε
    rw [hval]
    rw [hρ]
    norm_num

theorem isClosedEmbedding_handleCollarMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hRltR' : data.R < data.smoothRadius) (hδ : r ^ 2 / 2 < δ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε) (c + δ),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v)
    [NeZero k] [NeZero (m + 1 - k)] :
    Topology.IsClosedEmbedding (handleCollarMap hk c ε r data hε hεr v hcomplete) := by
  exact (contMDiff_handleCollarMap hk c ε r data hε hεr hRltR' hf hreg v hv hsupp hcomplete).continuous.isClosedEmbedding
    (handleCollarMap_injective hk c ε r δ data hε hr hεr hδ hf v hv hdfOn hrate hcomplete)

/-! ## Smooth embeddings of standard handles -/

theorem standardHandleContMDiff_of {n k : ℕ}
    (F : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → MorseModel n)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    [NeZero k] [NeZero (n - k)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin ((k - 1) + 1)) × EuclideanSpace ℝ (Fin (((n - k - 1) + 1)))) _ _
      (ModelProd (EuclideanHalfSpace ((k - 1) + 1)) (EuclideanHalfSpace ((n - k - 1) + 1))) _
      ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1)))
      (StandardHandle k (n - k)) _ (standardHandleChartedSpace k (n - k))
      (MorseModel n) _ _ (MorseModel n) _
      (𝓘(ℝ, MorseModel n)) (MorseModel n) _ _
      (⊤ : ℕ∞)
      (fun p : StandardHandle k (n - k) =>
        F ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace ((k - 1) + 1)) (ClosedCell k) :=
    closedCellChartedSpace k
  let _ : ChartedSpace (EuclideanHalfSpace ((n - k - 1) + 1)) (ClosedCell (n - k)) :=
    closedCellChartedSpace (n - k)
  have h1 : ContMDiff (modelWithCornersEuclideanHalfSpace ((k - 1) + 1))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (⊤ : ℕ∞)
      (fun u : ClosedCell k => (u : EuclideanSpace ℝ (Fin k))) :=
    closedCellInclusion_contMDiff_of k
  have h2 : ContMDiff (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)))) (⊤ : ℕ∞)
      (fun v : ClosedCell (n - k) => (v : EuclideanSpace ℝ (Fin (n - k)))) :=
    closedCellInclusion_contMDiff_of (n - k)
  have hprod : ContMDiff ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1)))
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin k))).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))))) (⊤ : ℕ∞)
      (fun p : StandardHandle k (n - k) =>
        ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
    exact ContMDiff.prodMap h1 h2
  have hF' : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin k))).prod
        (𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)))))
      (𝓘(ℝ, MorseModel n)) (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => F q) := by
    rw [contMDiff_iff]
    constructor
    · exact hF.continuous
    · intro x y
      apply hF.contDiffOn.congr
      intro q hq
      simp [extChartAt, chartAt_self_eq]
  have hfun : (fun p : StandardHandle k (n - k) =>
        F ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) =
      (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => F q) ∘
        (fun p : StandardHandle k (n - k) =>
          ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
    funext p
    rfl
  rw [hfun]
  exact hF'.comp hprod

theorem standardHandleContMDiffOn_of {n k : ℕ}
    (F : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → MorseModel n)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (handleSet k (n - k)))
    [NeZero k] [NeZero (n - k)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin ((k - 1) + 1)) × EuclideanSpace ℝ (Fin (((n - k - 1) + 1)))) _ _
      (ModelProd (EuclideanHalfSpace ((k - 1) + 1)) (EuclideanHalfSpace ((n - k - 1) + 1))) _
      ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1)))
      (StandardHandle k (n - k)) _ (standardHandleChartedSpace k (n - k))
      (MorseModel n) _ _ (MorseModel n) _
      (𝓘(ℝ, MorseModel n)) (MorseModel n) _ _
      (⊤ : ℕ∞)
      (fun p : StandardHandle k (n - k) =>
        F ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace ((k - 1) + 1)) (ClosedCell k) :=
    closedCellChartedSpace k
  let _ : ChartedSpace (EuclideanHalfSpace ((n - k - 1) + 1)) (ClosedCell (n - k)) :=
    closedCellChartedSpace (n - k)
  have h1 : ContMDiff (modelWithCornersEuclideanHalfSpace ((k - 1) + 1))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (⊤ : ℕ∞)
      (fun u : ClosedCell k => (u : EuclideanSpace ℝ (Fin k))) :=
    closedCellInclusion_contMDiff_of k
  have h2 : ContMDiff (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)))) (⊤ : ℕ∞)
      (fun v : ClosedCell (n - k) => (v : EuclideanSpace ℝ (Fin (n - k)))) :=
    closedCellInclusion_contMDiff_of (n - k)
  have hprod : ContMDiff ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1)))
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin k))).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))))) (⊤ : ℕ∞)
      (fun p : StandardHandle k (n - k) =>
        ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
    exact ContMDiff.prodMap h1 h2
  have hF' : ContMDiffOn ((𝓘(ℝ, EuclideanSpace ℝ (Fin k))).prod
        (𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)))))
      (𝓘(ℝ, MorseModel n)) (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => F q)
      (handleSet k (n - k)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hF.contMDiffOn
  have hmaps : Set.MapsTo
      (fun p : StandardHandle k (n - k) =>
        ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k)))))
      Set.univ (handleSet k (n - k)) := by
    intro p hp
    dsimp [handleSet]
    constructor
    · simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using p.1.2
    · simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using p.2.2
  have hfun : (fun p : StandardHandle k (n - k) =>
        F ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) =
      (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => F q) ∘
        (fun p : StandardHandle k (n - k) =>
          ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
    funext p
    rfl
  rw [hfun]
  exact contMDiffOn_univ.mp (hF'.comp hprod.contMDiffOn hmaps)

theorem contMDiff_modelHandleRoundMap {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    [NeZero k] [NeZero (n - k)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin ((k - 1) + 1)) × EuclideanSpace ℝ (Fin (((n - k - 1) + 1)))) _ _
      (ModelProd (EuclideanHalfSpace ((k - 1) + 1)) (EuclideanHalfSpace ((n - k - 1) + 1))) _
      ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((n - k - 1) + 1)))
      (StandardHandle k (n - k)) _ (standardHandleChartedSpace k (n - k))
      (MorseModel n) _ _ (MorseModel n) _
      (𝓘(ℝ, MorseModel n)) (MorseModel n) _ _
      (⊤ : ℕ∞)
      (modelHandleRoundMap hk ε r δ θ) := by
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (modelHandleRoundMapAmbient hk ε r δ θ)
      (handleSet k (n - k)) := by
    refine (contDiffOn_modelHandleRoundMap_ambient_closed hk ε r δ θ hε hδ hθ hδr hθr hr).mono ?_
    intro p hp
    dsimp [handleSet] at hp
    constructor
    · simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hp.1
    · simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hp.2
  have hmd := standardHandleContMDiffOn_of (F := modelHandleRoundMapAmbient hk ε r δ θ) hF
  have hfun : modelHandleRoundMap hk ε r δ θ = fun p : StandardHandle k (n - k) =>
      modelHandleRoundMapAmbient hk ε r δ θ
        ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k)))) := by
    funext p
    exact modelHandleRoundMap_eq_ambient hk ε r δ θ p
  rw [hfun]
  exact hmd

theorem standardHandleZeroContMDiff_of {n : ℕ}
    (F : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin n) → MorseModel n)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    [NeZero n] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin ((n - 1) + 1))) _ _
      (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace ((n - 1) + 1))) _
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod (modelWithCornersEuclideanHalfSpace ((n - 1) + 1)))
      (StandardHandle 0 n) _ (standardHandleZeroChartedSpace n)
      (MorseModel n) _ _ (MorseModel n) _
      (𝓘(ℝ, MorseModel n)) (MorseModel n) _ _
      (⊤ : ℕ∞)
      (fun p : StandardHandle 0 n =>
        F ((p.1 : EuclideanSpace ℝ (Fin 0)), (p.2 : EuclideanSpace ℝ (Fin n)))) := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (ClosedCell 0) :=
    closedCellZeroChartedSpace
  let _ : ChartedSpace (EuclideanHalfSpace ((n - 1) + 1)) (ClosedCell n) :=
    closedCellChartedSpace n
  have h1 : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
      (⊤ : ℕ∞)
      (fun u : ClosedCell 0 => (u : EuclideanSpace ℝ (Fin 0))) :=
    closedCellZeroInclusion_contMDiff
  have h2 : ContMDiff (modelWithCornersEuclideanHalfSpace ((n - 1) + 1))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (⊤ : ℕ∞)
      (fun v : ClosedCell n => (v : EuclideanSpace ℝ (Fin n))) :=
    closedCellInclusion_contMDiff_of n
  have hprod : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
        (modelWithCornersEuclideanHalfSpace ((n - 1) + 1)))
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin n)))) (⊤ : ℕ∞)
      (fun p : StandardHandle 0 n =>
        ((p.1 : EuclideanSpace ℝ (Fin 0)), (p.2 : EuclideanSpace ℝ (Fin n)))) := by
    exact ContMDiff.prodMap h1 h2
  have hF' : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
        (𝓘(ℝ, EuclideanSpace ℝ (Fin n))))
      (𝓘(ℝ, MorseModel n)) (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin n) => F q) := by
    rw [contMDiff_iff]
    constructor
    · exact hF.continuous
    · intro x y
      apply hF.contDiffOn.congr
      intro q hq
      simp [extChartAt, chartAt_self_eq]
  have hfun : (fun p : StandardHandle 0 n =>
        F ((p.1 : EuclideanSpace ℝ (Fin 0)), (p.2 : EuclideanSpace ℝ (Fin n)))) =
      (fun q : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin n) => F q) ∘
        (fun p : StandardHandle 0 n =>
          ((p.1 : EuclideanSpace ℝ (Fin 0)), (p.2 : EuclideanSpace ℝ (Fin n)))) := by
    funext p
    rfl
  rw [hfun]
  exact hF'.comp hprod

theorem standardHandleZeroContMDiffOn_of {n : ℕ}
    (F : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin n) → MorseModel n)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (handleSet 0 n))
    [NeZero n] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin ((n - 1) + 1))) _ _
      (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace ((n - 1) + 1))) _
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod (modelWithCornersEuclideanHalfSpace ((n - 1) + 1)))
      (StandardHandle 0 n) _ (standardHandleZeroChartedSpace n)
      (MorseModel n) _ _ (MorseModel n) _
      (𝓘(ℝ, MorseModel n)) (MorseModel n) _ _
      (⊤ : ℕ∞)
      (fun p : StandardHandle 0 n =>
        F ((p.1 : EuclideanSpace ℝ (Fin 0)), (p.2 : EuclideanSpace ℝ (Fin n)))) := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (ClosedCell 0) :=
    closedCellZeroChartedSpace
  let _ : ChartedSpace (EuclideanHalfSpace ((n - 1) + 1)) (ClosedCell n) :=
    closedCellChartedSpace n
  have h1 : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
      (⊤ : ℕ∞)
      (fun u : ClosedCell 0 => (u : EuclideanSpace ℝ (Fin 0))) :=
    closedCellZeroInclusion_contMDiff
  have h2 : ContMDiff (modelWithCornersEuclideanHalfSpace ((n - 1) + 1))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (⊤ : ℕ∞)
      (fun v : ClosedCell n => (v : EuclideanSpace ℝ (Fin n))) :=
    closedCellInclusion_contMDiff_of n
  have hprod : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
        (modelWithCornersEuclideanHalfSpace ((n - 1) + 1)))
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin n)))) (⊤ : ℕ∞)
      (fun p : StandardHandle 0 n =>
        ((p.1 : EuclideanSpace ℝ (Fin 0)), (p.2 : EuclideanSpace ℝ (Fin n)))) := by
    exact ContMDiff.prodMap h1 h2
  have hF' : ContMDiffOn ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
        (𝓘(ℝ, EuclideanSpace ℝ (Fin n))))
      (𝓘(ℝ, MorseModel n)) (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin n) => F q)
      (handleSet 0 n) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hF.contMDiffOn
  have hmaps : Set.MapsTo
      (fun p : StandardHandle 0 n =>
        ((p.1 : EuclideanSpace ℝ (Fin 0)), (p.2 : EuclideanSpace ℝ (Fin n))))
      Set.univ (handleSet 0 n) := by
    intro p hp
    dsimp [handleSet]
    constructor
    · simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using p.1.2
    · simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using p.2.2
  have hfun : (fun p : StandardHandle 0 n =>
        F ((p.1 : EuclideanSpace ℝ (Fin 0)), (p.2 : EuclideanSpace ℝ (Fin n)))) =
      (fun q : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin n) => F q) ∘
        (fun p : StandardHandle 0 n =>
          ((p.1 : EuclideanSpace ℝ (Fin 0)), (p.2 : EuclideanSpace ℝ (Fin n)))) := by
    funext p
    rfl
  rw [hfun]
  exact contMDiffOn_univ.mp (hF'.comp hprod.contMDiffOn hmaps)

theorem contMDiff_modelHandleRoundMap_zero {n : ℕ} (ε r δ θ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    [NeZero n] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin ((n - 1) + 1))) _ _
      (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace ((n - 1) + 1))) _
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod (modelWithCornersEuclideanHalfSpace ((n - 1) + 1)))
      (StandardHandle 0 n) _ (standardHandleZeroChartedSpace n)
      (MorseModel n) _ _ (MorseModel n) _
      (𝓘(ℝ, MorseModel n)) (MorseModel n) _ _
      (⊤ : ℕ∞)
      (modelHandleRoundMap (Nat.zero_le n) ε r δ θ) := by
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (modelHandleRoundMapAmbient (Nat.zero_le n) ε r δ θ)
      (handleSet 0 n) := by
    refine (contDiffOn_modelHandleRoundMap_ambient_closed (Nat.zero_le n) ε r δ θ hε hδ hθ hδr hθr hr).mono ?_
    intro p hp
    dsimp [handleSet] at hp
    constructor
    · simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hp.1
    · simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hp.2
  have hmd := standardHandleZeroContMDiffOn_of (F := modelHandleRoundMapAmbient (Nat.zero_le n) ε r δ θ) hF
  have hfun : modelHandleRoundMap (Nat.zero_le n) ε r δ θ = fun p : StandardHandle 0 n =>
      modelHandleRoundMapAmbient (Nat.zero_le n) ε r δ θ
        ((p.1 : EuclideanSpace ℝ (Fin 0)), (p.2 : EuclideanSpace ℝ (Fin n))) := by
    funext p
    exact modelHandleRoundMap_eq_ambient (Nat.zero_le n) ε r δ θ p
  rw [hfun]
  exact hmd

theorem standardHandleTopContMDiffOn_of {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n)) → MorseModel n)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (handleSet n (n - n)))
    [NeZero n] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin ((n - 1) + 1)) × EuclideanSpace ℝ (Fin 0)) _ _
      (ModelProd (EuclideanHalfSpace ((n - 1) + 1)) (EuclideanSpace ℝ (Fin 0))) _
      ((modelWithCornersEuclideanHalfSpace ((n - 1) + 1)).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))))
      (StandardHandle n (n - n)) _ (standardHandleTopSubChartedSpace n)
      (MorseModel n) _ _ (MorseModel n) _
      (𝓘(ℝ, MorseModel n)) (MorseModel n) _ _
      (⊤ : ℕ∞)
      (fun p : StandardHandle n (n - n) =>
        F ((p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin (n - n))))) := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace ((n - 1) + 1)) (ClosedCell n) :=
    closedCellChartedSpace n
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (ClosedCell 0) :=
    closedCellZeroChartedSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (ClosedCell (n - n)) :=
    closedCellSubSelfChartedSpace n
  have h1 : ContMDiff (modelWithCornersEuclideanHalfSpace ((n - 1) + 1))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (⊤ : ℕ∞)
      (fun u : ClosedCell n => (u : EuclideanSpace ℝ (Fin n))) :=
    closedCellInclusion_contMDiff_of n
  have h2 : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (𝓘(ℝ, EuclideanSpace ℝ (Fin (n - n))))
      (⊤ : ℕ∞)
      (fun v : ClosedCell (n - n) => (v : EuclideanSpace ℝ (Fin (n - n)))) := by
    simpa [closedCellSubSelfChartedSpace] using (closedCellSubSelfInclusion_contMDiff n)
  have hprod : ContMDiff ((modelWithCornersEuclideanHalfSpace ((n - 1) + 1)).prod
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))))
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin n))).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin (n - n))))) (⊤ : ℕ∞)
      (fun p : StandardHandle n (n - n) =>
        ((p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin (n - n))))) := by
    exact ContMDiff.prodMap h1 h2
  have hF' : ContMDiffOn ((𝓘(ℝ, EuclideanSpace ℝ (Fin n))).prod
        (𝓘(ℝ, EuclideanSpace ℝ (Fin (n - n)))))
      (𝓘(ℝ, MorseModel n)) (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n)) => F q)
      (handleSet n (n - n)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hF.contMDiffOn
  have hmaps : Set.MapsTo
      (fun p : StandardHandle n (n - n) =>
        ((p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin (n - n)))))
      Set.univ (handleSet n (n - n)) := by
    intro p hp
    dsimp [handleSet]
    constructor
    · simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using p.1.2
    · simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using p.2.2
  have hfun : (fun p : StandardHandle n (n - n) =>
        F ((p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin (n - n))))) =
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n)) => F q) ∘
        (fun p : StandardHandle n (n - n) =>
          ((p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin (n - n))))) := by
    funext p
    rfl
  rw [hfun]
  exact contMDiffOn_univ.mp (hF'.comp hprod.contMDiffOn hmaps)

theorem contMDiff_modelHandleRoundMap_top {n : ℕ} (ε r δ θ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    [NeZero n] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin ((n - 1) + 1)) × EuclideanSpace ℝ (Fin 0)) _ _
      (ModelProd (EuclideanHalfSpace ((n - 1) + 1)) (EuclideanSpace ℝ (Fin 0))) _
      ((modelWithCornersEuclideanHalfSpace ((n - 1) + 1)).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))))
      (StandardHandle n (n - n)) _ (standardHandleTopSubChartedSpace n)
      (MorseModel n) _ _ (MorseModel n) _
      (𝓘(ℝ, MorseModel n)) (MorseModel n) _ _
      (⊤ : ℕ∞)
      (modelHandleRoundMap (le_rfl : n ≤ n) ε r δ θ) := by
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (modelHandleRoundMapAmbient (le_rfl : n ≤ n) ε r δ θ)
      (handleSet n (n - n)) := by
    refine (contDiffOn_modelHandleRoundMap_ambient_closed (le_rfl : n ≤ n) ε r δ θ hε hδ hθ hδr hθr hr).mono ?_
    intro p hp
    dsimp [handleSet] at hp
    constructor
    · simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hp.1
    · simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hp.2
  have hmd := standardHandleTopContMDiffOn_of
    (F := modelHandleRoundMapAmbient (le_rfl : n ≤ n) ε r δ θ) hF
  have hfun : modelHandleRoundMap (le_rfl : n ≤ n) ε r δ θ =
      fun p : StandardHandle n (n - n) =>
        modelHandleRoundMapAmbient (le_rfl : n ≤ n) ε r δ θ
          ((p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin (n - n)))) := by
    funext p
    exact modelHandleRoundMap_eq_ambient (le_rfl : n ≤ n) ε r δ θ p
  rw [hfun]
  exact hmd

theorem modelHandleMap_contDiff {n k : ℕ} (hk : k ≤ n) (r ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk ((Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2)) • p.1) (r • p.2)) := by
  have hrew : (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk ((Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2)) • p.1) (r • p.2)) =
      fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2)) p.1)) (r • p.2) := by
    funext p
    rw [negPart_cellMap_smul hk]
  rw [hrew]
  exact recombine_contDiff_cocore hk r ε hε

noncomputable def handleEmbedding {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f) :
    StandardHandle k (n - k) → M :=
  fun p => data.χ (modelHandleMap hk ε r p)

noncomputable def handleRoundEmbedding {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f) :
    StandardHandle k (n - k) → M :=
  fun p => data.χ (modelHandleRoundMap hk ε r δ θ p)

noncomputable def handleRoundAttachingEmbedding {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f) :
    AttachingRegion k (n - k) → M :=
  fun p => data.χ (modelLowerRoundMap hk ε r δ θ (cocoreModelPoint hk ε r p))

theorem handleEmbedding_f_value {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 ≤ ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (p : StandardHandle k (n - k)) :
    f (handleEmbedding hk c ε r data p) = morseNormalForm hk c (modelHandleMap hk ε r p) := by
  change f (data.χ (modelHandleMap hk ε r p)) = morseNormalForm hk c (modelHandleMap hk ε r p)
  rw [data.normalForm_on (modelHandleMap hk ε r p) (le_trans (modelHandleMap_norm_le hk ε r hε p) hεr)]

theorem handleRoundEmbedding_f_value {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (p : StandardHandle k (n - k)) :
    f (handleRoundEmbedding hk c ε r δ θ data p) =
      morseNormalForm hk c (modelHandleRoundMap hk ε r δ θ p) := by
  change f (data.χ (modelHandleRoundMap hk ε r δ θ p)) =
    morseNormalForm hk c (modelHandleRoundMap hk ε r δ θ p)
  rw [data.normalForm_on (modelHandleRoundMap hk ε r δ θ p)
    (le_trans (modelHandleRoundMap_norm_le hk ε r δ θ hε hδ hθ hδr hθr hr p) hεr)]

theorem handleRoundEmbedding_attaching_eq_lower {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hr : 0 < r)
    (p : AttachingRegion k (n - k)) :
    handleRoundEmbedding hk c ε r δ θ data (attachingInclusion k (n - k) p) =
      handleRoundAttachingEmbedding hk c ε r δ θ data p := by
  dsimp [handleRoundEmbedding, attachingInclusion]
  change data.χ (modelHandleRoundMap hk ε r δ θ (cellBoundaryInclusion k p.1, p.2)) =
    handleRoundAttachingEmbedding hk c ε r δ θ data p
  have h1 := modelHandleRoundMap_attaching_eq_lower hk ε r δ θ hε hδ hθ hδr hr
    (cellBoundaryInclusion k p.1, p.2) (by
      change ‖((cellBoundaryInclusion k p.1 : ClosedCell k) : EuclideanSpace ℝ (Fin k))‖ = 1
      simpa [cellBoundaryInclusion] using p.1.2)
  have h2 := modelHandleMap_attachingRegion hk ε r p.1 p.2
  rw [h1]
  simpa [cocoreModelPoint, handleRoundAttachingEmbedding] using
    (congrArg (fun z : MorseModel n => data.χ (modelLowerRoundMap hk ε r δ θ z)) h2)

theorem contMDiff_handleRoundAttachingEmbedding {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.smoothRadius)
    [NeZero k] [NeZero (m + 1 - k)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin ((m + 1 - k - 1) + 1))) _ _
      (ModelProd (EuclideanSpace ℝ (Fin (k - 1))) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) _
      ((𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      (AttachingRegion k (m + 1 - k)) _ (attachingRegionChartedSpace k (m + 1 - k))
      (MorseModel (m + 1)) _ _ H _ I M _ _
      (⊤ : ℕ∞)
      (handleRoundAttachingEmbedding hk c ε r δ θ data) := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (k - 1))) (CellBoundary k) :=
    cellBoundaryChartedSpace k
  let _ : ChartedSpace (EuclideanHalfSpace ((m + 1 - k - 1) + 1)) (ClosedCell (m + 1 - k)) :=
    closedCellChartedSpace (m + 1 - k)
  let _ : ChartedSpace (EuclideanHalfSpace ((m + 1 - k - 1) + 1)) (ClosedCell ((m + 1 - k - 1) + 1)) :=
    closedCellChartedSpaceSucc (m + 1 - k - 1)
  let _ : IsManifold (𝓡 (k - 1)) (⊤ : ℕ∞) (CellBoundary k) := cellBoundaryIsManifold k
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)) (⊤ : ℕ∞)
      (ClosedCell ((m + 1 - k - 1) + 1)) := closedCellIsManifold (m + 1 - k - 1)
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)) (⊤ : ℕ∞)
      (ClosedCell (m + 1 - k)) :=
    isManifoldOfHomeomorph (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1))
      (closedCellReindexHomeo (m + 1 - k))
  let _ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin (k - 1)))
      (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) (AttachingRegion k (m + 1 - k)) :=
    attachingRegionChartedSpace k (m + 1 - k)
  let Iatt : ModelWithCorners ℝ
      (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin ((m + 1 - k - 1) + 1)))
      (ModelProd (EuclideanSpace ℝ (Fin (k - 1))) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) :=
    (𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1))
  let _ : IsManifold Iatt (⊤ : ℕ∞) (AttachingRegion k (m + 1 - k)) :=
    attachingRegionIsManifold k (m + 1 - k)
  have hrecomb : ContMDiff Iatt (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) => cocoreModelPoint hk ε r p) := by
    simpa [Iatt, cocoreModelPoint] using (attachingRegionContMDiff_of
      (F := fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1 - k)) =>
        recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖q.2‖ ^ 2)) q.1)) (r • q.2))
      (recombine_contDiff_cocore hk r ε hε))
  have hrecombOn : ContMDiffOn Iatt (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) => cocoreModelPoint hk ε r p) Set.univ := by
    rw [contMDiffOn_univ]
    exact hrecomb
  have hlower : ContMDiff (𝓘(ℝ, MorseModel (m + 1))) (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (modelLowerRoundMap hk ε r δ θ) :=
    contMDiff_modelLowerRoundMap hk ε r δ θ hθ hδ hδr hθr
  have hcomp : ContMDiff Iatt (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) =>
        modelLowerRoundMap hk ε r δ θ (cocoreModelPoint hk ε r p)) :=
    hlower.comp hrecomb
  have hcompOn : ContMDiffOn Iatt (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) =>
        modelLowerRoundMap hk ε r δ θ (cocoreModelPoint hk ε r p)) Set.univ := by
    rw [contMDiffOn_univ]
    exact hcomp
  have hball : ∀ p : AttachingRegion k (m + 1 - k),
      modelLowerRoundMap hk ε r δ θ (cocoreModelPoint hk ε r p) ∈
        Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    intro p
    have hlt : ‖modelLowerRoundMap hk ε r δ θ (cocoreModelPoint hk ε r p)‖ < data.smoothRadius :=
      lt_of_le_of_lt (morseNorm_piNorm_le (modelLowerRoundMap hk ε r δ θ (cocoreModelPoint hk ε r p)))
        (lt_of_le_of_lt (modelLowerRoundMap_cocore_norm_le hk ε r δ θ hε hδ hθ hδr p) hεr')
    simpa [Metric.mem_ball, dist_eq_norm] using hlt
  have hχ : ContMDiffOn Iatt I (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) =>
        data.χ (modelLowerRoundMap hk ε r δ θ (cocoreModelPoint hk ε r p))) Set.univ := by
    refine data.contMDiffOn.comp hcompOn ?_
    intro p hp
    exact hball p
  have hχ' : ContMDiff Iatt I (⊤ : ℕ∞)
      (fun p : AttachingRegion k (m + 1 - k) =>
        data.χ (modelLowerRoundMap hk ε r δ θ (cocoreModelPoint hk ε r p))) := by
    rw [← contMDiffOn_univ]
    exact hχ
  exact hχ'.congr (by intro p; rfl)

theorem handleRoundEmbedding_injective {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R) :
    Function.Injective (handleRoundEmbedding hk c ε r δ θ data) := by
  intro p q h
  have hχ : data.χ (modelHandleRoundMap hk ε r δ θ p) = data.χ (modelHandleRoundMap hk ε r δ θ q) := by
    simpa [handleRoundEmbedding] using h
  have hnormb : ∀ x : StandardHandle k (n - k),
      morseNorm n (modelHandleRoundMap hk ε r δ θ x) ≤ data.R := by
    intro x
    exact le_trans (modelHandleRoundMap_norm_le hk ε r δ θ hε hδ hθ hδr hθr hr x) hεr
  have hsrc_p : modelHandleRoundMap hk ε r δ θ p ∈ data.χ.source :=
    data.closedBall_subset_source (modelHandleRoundMap hk ε r δ θ p) (hnormb p)
  have hsrc_q : modelHandleRoundMap hk ε r δ θ q ∈ data.χ.source :=
    data.closedBall_subset_source (modelHandleRoundMap hk ε r δ θ q) (hnormb q)
  have hy : modelHandleRoundMap hk ε r δ θ p = modelHandleRoundMap hk ε r δ θ q :=
    data.χ.injOn hsrc_p hsrc_q hχ
  exact modelHandleRoundMap_injective hk ε r δ θ hε hδ hθ hδr hθr hr p q hy

theorem handleRoundEmbedding_continuous {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R) :
    Continuous (handleRoundEmbedding hk c ε r δ θ data) := by
  have hproj : Continuous (fun p : StandardHandle k (n - k) =>
      ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
    fun_prop
  have hcont : ContinuousOn (modelHandleRoundMapAmbient hk ε r δ θ)
      {q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) |
        ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1} :=
    (contDiffOn_modelHandleRoundMap_ambient_closed hk ε r δ θ hε hδ hθ hδr hθr hr).continuousOn
  have hmmap : Continuous (fun p : StandardHandle k (n - k) =>
      modelHandleRoundMap hk ε r δ θ p) := by
    have hcomp : Continuous (fun p : StandardHandle k (n - k) =>
        modelHandleRoundMapAmbient hk ε r δ θ
          ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) :=
      hcont.comp_continuous hproj (by
        intro p
        constructor
        · simpa using p.1.2
        · simpa using p.2.2)
    simpa [modelHandleRoundMap_eq_ambient] using hcomp
  have hmap : Set.MapsTo (fun p : StandardHandle k (n - k) =>
      modelHandleRoundMap hk ε r δ θ p) Set.univ data.χ.source := by
    intro p hp
    exact data.closedBall_subset_source (modelHandleRoundMap hk ε r δ θ p)
      (le_trans (modelHandleRoundMap_norm_le hk ε r δ θ hε hδ hθ hδr hθr hr p) hεr)
  have hcontOn : ContinuousOn (fun p : StandardHandle k (n - k) =>
      data.χ (modelHandleRoundMap hk ε r δ θ p)) Set.univ :=
    data.χ.continuousOn_toFun.comp hmmap.continuousOn hmap
  change Continuous (fun p : StandardHandle k (n - k) => data.χ (modelHandleRoundMap hk ε r δ θ p))
  exact (continuousOn_univ.mp hcontOn)

theorem handleEmbedding_attachingRegion {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (p : AttachingRegion k (n - k)) :
    handleEmbedding hk c ε r data (attachingInclusion k (n - k) p) =
      (cocoreAttachingEmbedding hk c ε r data hε hεr p).1 := by
  dsimp [handleEmbedding, cocoreAttachingEmbedding, attachingInclusion]
  change data.χ (modelHandleMap hk ε r (cellBoundaryInclusion k p.1, p.2)) =
    data.χ (cocoreModelPoint hk ε r p)
  rw [modelHandleMap_attachingRegion]
  rfl

theorem handleEmbedding_mem_lower_iff {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (p : StandardHandle k (n - k)) :
    handleEmbedding hk c ε r data p ∈ sublevel f (c - ε) ↔
      ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 1 := by
  change f (handleEmbedding hk c ε r data p) ≤ c - ε ↔
    ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 1
  rw [handleEmbedding_f_value hk c ε r data (le_of_lt hε) hεr p]
  constructor
  · intro hle
    have heq : morseNormalForm hk c (modelHandleMap hk ε r p) = c - ε :=
      le_antisymm hle (modelHandleMap_f_ge hk c ε r (le_of_lt hε) p)
    exact (modelHandleMap_f_eq_lower_iff hk c ε r hε p).1 heq
  · intro hx
    have heq : morseNormalForm hk c (modelHandleMap hk ε r p) = c - ε :=
      (modelHandleMap_f_eq_lower_iff hk c ε r hε p).2 hx
    exact le_of_eq heq

theorem handleEmbedding_mem_sublevel {n k : ℕ} (hk : k ≤ n) (c ε r b : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 ≤ ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hb : c + r ^ 2 / 2 ≤ b) (p : StandardHandle k (n - k)) :
    handleEmbedding hk c ε r data p ∈ sublevel f b := by
  change f (handleEmbedding hk c ε r data p) ≤ b
  rw [handleEmbedding_f_value hk c ε r data hε hεr p]
  exact le_trans (modelHandleMap_f_le hk c ε r hε p) hb

theorem handleEmbedding_injective {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R) :
    Function.Injective (handleEmbedding hk c ε r data) := by
  intro p q h
  have hχ : data.χ (modelHandleMap hk ε r p) = data.χ (modelHandleMap hk ε r q) := by
    simpa [handleEmbedding] using h
  have hnormb : ∀ x : StandardHandle k (n - k),
      morseNorm n (modelHandleMap hk ε r x) ≤ data.R := by
    intro x
    exact le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) x) hεr
  have hsrc_p : modelHandleMap hk ε r p ∈ data.χ.source :=
    data.closedBall_subset_source (modelHandleMap hk ε r p) (hnormb p)
  have hsrc_q : modelHandleMap hk ε r q ∈ data.χ.source :=
    data.closedBall_subset_source (modelHandleMap hk ε r q) (hnormb q)
  have hy : modelHandleMap hk ε r p = modelHandleMap hk ε r q :=
    data.χ.injOn hsrc_p hsrc_q hχ
  exact modelHandleMap_injective hk ε r hε hr hy

theorem contMDiff_handleEmbedding {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hRltR' : data.R < data.smoothRadius)
    [NeZero k] [NeZero (m + 1 - k)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin ((k - 1) + 1)) × EuclideanSpace ℝ (Fin (((m + 1 - k - 1) + 1)))) _ _
      (ModelProd (EuclideanHalfSpace ((k - 1) + 1)) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) _
      ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      (StandardHandle k (m + 1 - k)) _ (standardHandleChartedSpace k (m + 1 - k))
      (MorseModel (m + 1)) _ _ H _ I M _ _
      (⊤ : ℕ∞)
      (handleEmbedding hk c ε r data) := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace ((k - 1) + 1)) (ClosedCell k) :=
    closedCellChartedSpace k
  let _ : ChartedSpace (EuclideanHalfSpace ((m + 1 - k - 1) + 1)) (ClosedCell (m + 1 - k)) :=
    closedCellChartedSpace (m + 1 - k)
  have hrecomb : ContMDiff ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : StandardHandle k (m + 1 - k) => modelHandleMap hk ε r p) := by
    exact standardHandleContMDiff_of
      (F := fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1 - k)) =>
        recombine hk ((Real.sqrt (2 * ε + r ^ 2 * ‖q.2‖ ^ 2)) • q.1) (r • q.2))
      (modelHandleMap_contDiff hk r ε hε)
  have hrecombOn : ContMDiffOn ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : StandardHandle k (m + 1 - k) => modelHandleMap hk ε r p) Set.univ := by
    rw [contMDiffOn_univ]
    exact hrecomb
  have hball : ∀ p : StandardHandle k (m + 1 - k),
      modelHandleMap hk ε r p ∈ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    intro p
    have hnormb : morseNorm (m + 1) (modelHandleMap hk ε r p) ≤ data.R := by
      exact le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) p) hεr
    have hlt : ‖modelHandleMap hk ε r p‖ < data.smoothRadius :=
      lt_of_le_of_lt (morseNorm_piNorm_le (modelHandleMap hk ε r p)) (lt_of_le_of_lt hnormb hRltR')
    simpa [Metric.mem_ball, dist_eq_norm] using hlt
  have hχ : ContMDiffOn ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      I (⊤ : ℕ∞)
      (fun p : StandardHandle k (m + 1 - k) => data.χ (modelHandleMap hk ε r p)) Set.univ := by
    refine data.contMDiffOn.comp hrecombOn ?_
    intro p hp
    exact hball p
  have hχ' : ContMDiff ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      I (⊤ : ℕ∞)
      (fun p : StandardHandle k (m + 1 - k) => data.χ (modelHandleMap hk ε r p)) := by
    rw [← contMDiffOn_univ]
    exact hχ
  exact hχ'.congr (by intro p; rfl)

theorem contMDiff_handleRoundEmbedding {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hRltR' : data.R < data.smoothRadius)
    [NeZero k] [NeZero (m + 1 - k)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin ((k - 1) + 1)) × EuclideanSpace ℝ (Fin (((m + 1 - k - 1) + 1)))) _ _
      (ModelProd (EuclideanHalfSpace ((k - 1) + 1)) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) _
      ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      (StandardHandle k (m + 1 - k)) _ (standardHandleChartedSpace k (m + 1 - k))
      (MorseModel (m + 1)) _ _ H _ I M _ _
      (⊤ : ℕ∞)
      (fun p : StandardHandle k (m + 1 - k) => data.χ (modelHandleRoundMap hk ε r δ θ p)) := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace ((k - 1) + 1)) (ClosedCell k) :=
    closedCellChartedSpace k
  let _ : ChartedSpace (EuclideanHalfSpace ((m + 1 - k - 1) + 1)) (ClosedCell (m + 1 - k)) :=
    closedCellChartedSpace (m + 1 - k)
  have hrecomb : ContMDiff ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : StandardHandle k (m + 1 - k) => modelHandleRoundMap hk ε r δ θ p) :=
    contMDiff_modelHandleRoundMap hk ε r δ θ hε hδ hθ hδr hθr hr
  have hrecombOn : ContMDiffOn ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : StandardHandle k (m + 1 - k) => modelHandleRoundMap hk ε r δ θ p) Set.univ := by
    rw [contMDiffOn_univ]
    exact hrecomb
  have hball : ∀ p : StandardHandle k (m + 1 - k),
      modelHandleRoundMap hk ε r δ θ p ∈ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    intro p
    have hnormb : morseNorm (m + 1) (modelHandleRoundMap hk ε r δ θ p) ≤ data.R := by
      exact le_trans (modelHandleRoundMap_norm_le hk ε r δ θ hε hδ hθ hδr hθr hr p) hεr
    have hlt : ‖modelHandleRoundMap hk ε r δ θ p‖ < data.smoothRadius :=
      lt_of_le_of_lt (morseNorm_piNorm_le (modelHandleRoundMap hk ε r δ θ p))
        (lt_of_le_of_lt hnormb hRltR')
    simpa [Metric.mem_ball, dist_eq_norm] using hlt
  have hχ : ContMDiffOn ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      I (⊤ : ℕ∞)
      (fun p : StandardHandle k (m + 1 - k) => data.χ (modelHandleRoundMap hk ε r δ θ p)) Set.univ := by
    refine data.contMDiffOn.comp hrecombOn ?_
    intro p hp
    exact hball p
  have hχ' : ContMDiff ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      I (⊤ : ℕ∞)
      (fun p : StandardHandle k (m + 1 - k) => data.χ (modelHandleRoundMap hk ε r δ θ p)) := by
    rw [← contMDiffOn_univ]
    exact hχ
  exact hχ'.congr (by intro p; rfl)

theorem contMDiff_handleRoundEmbedding_zero {m : ℕ} (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) 0 (Nat.zero_le (m + 1)) c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hRltR' : data.R < data.smoothRadius)
    [NeZero (m + 1)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (((m + 1 - 1) + 1)))) _ _
      (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace ((m + 1 - 1) + 1))) _
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1)))
      (StandardHandle 0 (m + 1)) _ (standardHandleZeroChartedSpace (m + 1))
      (MorseModel (m + 1)) _ _ H _ I M _ _
      (⊤ : ℕ∞)
      (fun p : StandardHandle 0 (m + 1) => data.χ (modelHandleRoundMap (Nat.zero_le (m + 1)) ε r δ θ p)) := by
  classical
  let _ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0))
      (EuclideanHalfSpace ((m + 1 - 1) + 1))) (StandardHandle 0 (m + 1)) :=
    standardHandleZeroChartedSpace (m + 1)
  have hrecomb : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1)))
      (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : StandardHandle 0 (m + 1) => modelHandleRoundMap (Nat.zero_le (m + 1)) ε r δ θ p) :=
    contMDiff_modelHandleRoundMap_zero ε r δ θ hε hδ hθ hδr hθr hr
  have hrecombOn : ContMDiffOn ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1)))
      (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : StandardHandle 0 (m + 1) => modelHandleRoundMap (Nat.zero_le (m + 1)) ε r δ θ p) Set.univ := by
    rw [contMDiffOn_univ]
    exact hrecomb
  have hball : ∀ p : StandardHandle 0 (m + 1),
      modelHandleRoundMap (Nat.zero_le (m + 1)) ε r δ θ p ∈ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    intro p
    have hnormb : morseNorm (m + 1) (modelHandleRoundMap (Nat.zero_le (m + 1)) ε r δ θ p) ≤ data.R := by
      exact le_trans (modelHandleRoundMap_norm_le (Nat.zero_le (m + 1)) ε r δ θ hε hδ hθ hδr hθr hr p) hεr
    have hlt : ‖modelHandleRoundMap (Nat.zero_le (m + 1)) ε r δ θ p‖ < data.smoothRadius :=
      lt_of_le_of_lt (morseNorm_piNorm_le (modelHandleRoundMap (Nat.zero_le (m + 1)) ε r δ θ p))
        (lt_of_le_of_lt hnormb hRltR')
    simpa [Metric.mem_ball, dist_eq_norm] using hlt
  have hχ : ContMDiffOn ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1)))
      I (⊤ : ℕ∞)
      (fun p : StandardHandle 0 (m + 1) => data.χ (modelHandleRoundMap (Nat.zero_le (m + 1)) ε r δ θ p))
      Set.univ := by
    refine data.contMDiffOn.comp hrecombOn ?_
    intro p hp
    exact hball p
  have hχ' : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1)))
      I (⊤ : ℕ∞)
      (fun p : StandardHandle 0 (m + 1) => data.χ (modelHandleRoundMap (Nat.zero_le (m + 1)) ε r δ θ p)) := by
    rw [← contMDiffOn_univ]
    exact hχ
  exact hχ'.congr (by intro p; rfl)

theorem contMDiff_handleRoundEmbedding_top {m : ℕ} (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) (m + 1) (le_rfl : m + 1 ≤ m + 1) c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hRltR' : data.R < data.smoothRadius)
    [NeZero (m + 1)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin (((m + 1 - 1) + 1))) × EuclideanSpace ℝ (Fin 0)) _ _
      (ModelProd (EuclideanHalfSpace (((m + 1 - 1) + 1))) (EuclideanSpace ℝ (Fin 0))) _
      ((modelWithCornersEuclideanHalfSpace (((m + 1 - 1) + 1))).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))))
      (StandardHandle (m + 1) (m + 1 - (m + 1))) _ (standardHandleTopSubChartedSpace (m + 1))
      (MorseModel (m + 1)) _ _ H _ I M _ _
      (⊤ : ℕ∞)
      (fun p : StandardHandle (m + 1) (m + 1 - (m + 1)) => data.χ (modelHandleRoundMap (le_rfl : m + 1 ≤ m + 1) ε r δ θ p)) := by
  classical
  let _ : ChartedSpace (ModelProd (EuclideanHalfSpace (((m + 1 - 1) + 1)))
      (EuclideanSpace ℝ (Fin 0))) (StandardHandle (m + 1) (m + 1 - (m + 1))) :=
    standardHandleTopSubChartedSpace (m + 1)
  have hrecomb : ContMDiff ((modelWithCornersEuclideanHalfSpace (((m + 1 - 1) + 1))).prod
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))))
      (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : StandardHandle (m + 1) (m + 1 - (m + 1)) => modelHandleRoundMap (le_rfl : m + 1 ≤ m + 1) ε r δ θ p) :=
    contMDiff_modelHandleRoundMap_top ε r δ θ hε hδ hθ hδr hθr hr
  have hrecombOn : ContMDiffOn ((modelWithCornersEuclideanHalfSpace (((m + 1 - 1) + 1))).prod
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))))
      (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : StandardHandle (m + 1) (m + 1 - (m + 1)) => modelHandleRoundMap (le_rfl : m + 1 ≤ m + 1) ε r δ θ p)
      Set.univ := by
    rw [contMDiffOn_univ]
    exact hrecomb
  have hball : ∀ p : StandardHandle (m + 1) (m + 1 - (m + 1)),
      modelHandleRoundMap (le_rfl : m + 1 ≤ m + 1) ε r δ θ p ∈
        Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    intro p
    have hnormb : morseNorm (m + 1) (modelHandleRoundMap (le_rfl : m + 1 ≤ m + 1) ε r δ θ p) ≤ data.R := by
      exact le_trans (modelHandleRoundMap_norm_le (le_rfl : m + 1 ≤ m + 1) ε r δ θ hε hδ hθ hδr hθr hr p) hεr
    have hlt : ‖modelHandleRoundMap (le_rfl : m + 1 ≤ m + 1) ε r δ θ p‖ < data.smoothRadius :=
      lt_of_le_of_lt (morseNorm_piNorm_le (modelHandleRoundMap (le_rfl : m + 1 ≤ m + 1) ε r δ θ p))
        (lt_of_le_of_lt hnormb hRltR')
    simpa [Metric.mem_ball, dist_eq_norm] using hlt
  have hχ : ContMDiffOn ((modelWithCornersEuclideanHalfSpace (((m + 1 - 1) + 1))).prod
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))))
      I (⊤ : ℕ∞)
      (fun p : StandardHandle (m + 1) (m + 1 - (m + 1)) => data.χ (modelHandleRoundMap (le_rfl : m + 1 ≤ m + 1) ε r δ θ p))
      Set.univ := by
    refine data.contMDiffOn.comp hrecombOn ?_
    intro p hp
    exact hball p
  have hχ' : ContMDiff ((modelWithCornersEuclideanHalfSpace (((m + 1 - 1) + 1))).prod
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))))
      I (⊤ : ℕ∞)
      (fun p : StandardHandle (m + 1) (m + 1 - (m + 1)) => data.χ (modelHandleRoundMap (le_rfl : m + 1 ≤ m + 1) ε r δ θ p)) := by
    rw [← contMDiffOn_univ]
    exact hχ
  exact hχ'.congr (by intro p; rfl)

theorem contMDiff_zeroHandleEmbedding {m : ℕ} (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) 0 (Nat.zero_le (m + 1)) c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hRltR' : data.R < data.smoothRadius)
    [NeZero (m + 1)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (((m + 1 - 1) + 1)))) _ _
      (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace ((m + 1 - 1) + 1))) _
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1)))
      (StandardHandle 0 (m + 1)) _ (standardHandleZeroChartedSpace (m + 1))
      (MorseModel (m + 1)) _ _ H _ I M _ _
      (⊤ : ℕ∞)
      (handleEmbedding (Nat.zero_le (m + 1)) c ε r data) := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (ClosedCell 0) :=
    closedCellZeroChartedSpace
  let _ : ChartedSpace (EuclideanHalfSpace ((m + 1 - 1) + 1)) (ClosedCell (m + 1)) :=
    closedCellChartedSpace (m + 1)
  have hrecomb : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1)))
      (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : StandardHandle 0 (m + 1) => modelHandleMap (Nat.zero_le (m + 1)) ε r p) := by
    exact standardHandleZeroContMDiff_of
      (F := fun q : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (m + 1)) =>
        recombine (Nat.zero_le (m + 1)) ((Real.sqrt (2 * ε + r ^ 2 * ‖q.2‖ ^ 2)) • q.1) (r • q.2))
      (modelHandleMap_contDiff (Nat.zero_le (m + 1)) r ε hε)
  have hrecombOn : ContMDiffOn ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1)))
      (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun p : StandardHandle 0 (m + 1) => modelHandleMap (Nat.zero_le (m + 1)) ε r p) Set.univ := by
    rw [contMDiffOn_univ]
    exact hrecomb
  have hball : ∀ p : StandardHandle 0 (m + 1),
      modelHandleMap (Nat.zero_le (m + 1)) ε r p ∈ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    intro p
    have hnormb : morseNorm (m + 1) (modelHandleMap (Nat.zero_le (m + 1)) ε r p) ≤ data.R := by
      exact le_trans (modelHandleMap_norm_le (Nat.zero_le (m + 1)) ε r (le_of_lt hε) p) hεr
    have hlt : ‖modelHandleMap (Nat.zero_le (m + 1)) ε r p‖ < data.smoothRadius :=
      lt_of_le_of_lt (morseNorm_piNorm_le (modelHandleMap (Nat.zero_le (m + 1)) ε r p))
        (lt_of_le_of_lt hnormb hRltR')
    simpa [Metric.mem_ball, dist_eq_norm] using hlt
  have hχ : ContMDiffOn ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1)))
      I (⊤ : ℕ∞)
      (fun p : StandardHandle 0 (m + 1) => data.χ (modelHandleMap (Nat.zero_le (m + 1)) ε r p))
      Set.univ := by
    refine data.contMDiffOn.comp hrecombOn ?_
    intro p hp
    exact hball p
  have hχ' : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1)))
      I (⊤ : ℕ∞)
      (fun p : StandardHandle 0 (m + 1) => data.χ (modelHandleMap (Nat.zero_le (m + 1)) ε r p)) := by
    rw [← contMDiffOn_univ]
    exact hχ
  exact hχ'.congr (by intro p; rfl)

theorem isClosedEmbedding_handleEmbedding {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
    [T2Space M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hRltR' : data.R < data.smoothRadius)
    [NeZero k] [NeZero (m + 1 - k)] :
    Topology.IsClosedEmbedding (handleEmbedding hk c ε r data) := by
  let _ : ChartedSpace (ModelProd (EuclideanHalfSpace ((k - 1) + 1))
      (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) (StandardHandle k (m + 1 - k)) :=
    standardHandleChartedSpace k (m + 1 - k)
  exact (contMDiff_handleEmbedding hk c ε r data hε hεr hRltR').continuous.isClosedEmbedding
    (handleEmbedding_injective hk c ε r data hε hr hεr)

theorem isClosedEmbedding_zeroHandleEmbedding {m : ℕ} (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
    [T2Space M] {f : M → ℝ}
    (data : MorseChart (m + 1) 0 (Nat.zero_le (m + 1)) c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hRltR' : data.R < data.smoothRadius)
    [NeZero (m + 1)] :
    Topology.IsClosedEmbedding (handleEmbedding (Nat.zero_le (m + 1)) c ε r data) := by
  let _ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0))
      (EuclideanHalfSpace ((m + 1 - 1) + 1))) (StandardHandle 0 (m + 1)) :=
    standardHandleZeroChartedSpace (m + 1)
  exact (contMDiff_zeroHandleEmbedding c ε r data hε hεr hRltR').continuous.isClosedEmbedding
    (handleEmbedding_injective (Nat.zero_le (m + 1)) c ε r data hε hr hεr)

noncomputable def closedCellClamp (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ClosedCell n :=
  ⟨(max ‖x‖ 1)⁻¹ • x, by
    have hpos : 0 < max ‖x‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right ‖x‖ 1)
    have hle : ‖x‖ ≤ max ‖x‖ 1 := le_max_left ‖x‖ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))]
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_one hpos).mpr hle⟩

theorem continuous_closedCellClamp (n : ℕ) : Continuous (closedCellClamp n) := by
  refine Continuous.subtype_mk ?_ (fun x => by
    have hpos : 0 < max ‖x‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right ‖x‖ 1)
    have hle : ‖x‖ ≤ max ‖x‖ 1 := le_max_left ‖x‖ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))]
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_one hpos).mpr hle)
  have hf : Continuous (fun x : EuclideanSpace ℝ (Fin n) => (max ‖x‖ 1)⁻¹) := by
    refine Continuous.inv₀ ?_ (fun x => ?_)
    · exact continuous_norm.max continuous_const
    · exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right ‖x‖ 1))
  exact hf.smul continuous_id

theorem closedCellContMDiff_of {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → MorseModel n)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    [NeZero n] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin ((n - 1) + 1))) _ _
      (EuclideanHalfSpace ((n - 1) + 1)) _ (modelWithCornersEuclideanHalfSpace ((n - 1) + 1))
      (ClosedCell n) _ (closedCellChartedSpace n)
      (MorseModel n) _ _ (MorseModel n) _
      (𝓘(ℝ, MorseModel n)) (MorseModel n) _ _
      (⊤ : ℕ∞)
      (fun x : ClosedCell n => F (x : EuclideanSpace ℝ (Fin n))) := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace ((n - 1) + 1)) (ClosedCell n) :=
    closedCellChartedSpace n
  have h1 : ContMDiff (modelWithCornersEuclideanHalfSpace ((n - 1) + 1))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (⊤ : ℕ∞)
      (fun u : ClosedCell n => (u : EuclideanSpace ℝ (Fin n))) :=
    closedCellInclusion_contMDiff_of n
  have hF' : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (𝓘(ℝ, MorseModel n)) (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin n) => F q) := by
    rw [contMDiff_iff]
    constructor
    · exact hF.continuous
    · intro x y
      apply hF.contDiffOn.congr
      intro q hq
      simp [extChartAt, chartAt_self_eq]
  have hfun : (fun x : ClosedCell n => F (x : EuclideanSpace ℝ (Fin n))) =
      (fun q : EuclideanSpace ℝ (Fin n) => F q) ∘
        (fun x : ClosedCell n => (x : EuclideanSpace ℝ (Fin n))) := by
    funext x
    rfl
  rw [hfun]
  exact hF'.comp h1

noncomputable def topHandleEmbedding {m : ℕ} (c ε : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) (m + 1) (le_rfl : m + 1 ≤ m + 1) c I f) :
    ClosedCell (m + 1) → M :=
  fun x => data.χ ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1))))

theorem morseNorm_top_smul {m : ℕ} (ε : ℝ) (x : ClosedCell (m + 1)) :
    morseNorm (m + 1) ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1)))) ≤
      Real.sqrt (2 * ε) := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 1 := x.2
  have hnorm : morseNorm (m + 1) ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1)))) =
      ‖(Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
    simp [morseNorm]
  rw [hnorm]
  rw [norm_smul]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  simpa using (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg (2 * ε)))

theorem topHandleEmbedding_f_value {m : ℕ} (c ε : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) (m + 1) (le_rfl : m + 1 ≤ m + 1) c I f)
    (hε : 0 ≤ ε) (hεr : Real.sqrt (2 * ε) ≤ data.R)
    (x : ClosedCell (m + 1)) :
    f (topHandleEmbedding c ε data x) =
      c - ε * ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := by
  change f (data.χ ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1))))) =
    c - ε * ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2
  rw [data.normalForm_on ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1))))
    (le_trans (morseNorm_top_smul ε x) hεr)]
  · rw [morseNormalForm_split (le_rfl : m + 1 ≤ m + 1) c
      ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1))))]
    have hpos : posPart (le_rfl : m + 1 ≤ m + 1)
        ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1)))) =
        (0 : EuclideanSpace ℝ (Fin (m + 1 - (m + 1)))) :=
      posPart_top _
    have hnormNeg : ‖negPart (le_rfl : m + 1 ≤ m + 1)
        ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1))))‖ ^ 2 =
        ‖(Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      rw [EuclideanSpace.real_norm_sq_eq ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1))))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [negPart_top]
      rfl
    have hnormSmul : ‖(Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 =
        2 * ε * ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := by
      rw [norm_smul]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [mul_pow]
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε)]
    rw [hpos, hnormNeg, hnormSmul]
    simp
    ring

theorem topHandleEmbedding_mem_lower_iff {m : ℕ} (c ε : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) (m + 1) (le_rfl : m + 1 ≤ m + 1) c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε) ≤ data.R)
    (x : ClosedCell (m + 1)) :
    topHandleEmbedding c ε data x ∈ sublevel f (c - ε) ↔
      ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
  change f (topHandleEmbedding c ε data x) ≤ c - ε ↔
    ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1
  rw [topHandleEmbedding_f_value c ε data (le_of_lt hε) hεr x]
  constructor
  · intro hle
    have hx : ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 1 := x.2
    have hsq : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := by
      nlinarith only [hε, hle]
    have hsq' : ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 ≤ 1 := by
      have hneg : -1 ≤ ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
        linarith [norm_nonneg (x : EuclideanSpace ℝ (Fin (m + 1)))]
      exact (sq_le_sq' hneg hx).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
    have hx2 : ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 = 1 := le_antisymm hsq' hsq
    rcases sq_eq_one_iff.mp hx2 with h1 | h2
    · exact h1
    · linarith [norm_nonneg (x : EuclideanSpace ℝ (Fin (m + 1)))]
  · intro hx
    have hsq : ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 = 1 := by
      rw [hx]
      norm_num
    rw [hsq]
    norm_num

theorem topHandleEmbedding_mem_sublevel {m : ℕ} (c ε b : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) (m + 1) (le_rfl : m + 1 ≤ m + 1) c I f)
    (hε : 0 ≤ ε) (hεr : Real.sqrt (2 * ε) ≤ data.R)
    (hb : c ≤ b) (x : ClosedCell (m + 1)) :
    topHandleEmbedding c ε data x ∈ sublevel f b := by
  change f (topHandleEmbedding c ε data x) ≤ b
  rw [topHandleEmbedding_f_value c ε data hε hεr x]
  have hx : 0 ≤ ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := sq_nonneg _
  nlinarith only [hx, hε, hb]

theorem topHandleEmbedding_attachingRegion {m : ℕ} (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) (m + 1) (le_rfl : m + 1 ≤ m + 1) c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (u : CellBoundary (m + 1)) :
    topHandleEmbedding c ε data (cellBoundaryInclusion (m + 1) u) =
      (cocoreAttachingEmbedding (le_rfl : m + 1 ≤ m + 1) c ε r data hε hεr
        (u, ⟨0, by simp⟩)).1 := by
  dsimp [topHandleEmbedding, cocoreAttachingEmbedding]
  change data.χ ((Real.sqrt (2 * ε)) • (u : EuclideanSpace ℝ (Fin (m + 1)))) =
    data.χ (cocoreModelPoint (le_rfl : m + 1 ≤ m + 1) ε r
      (u, ⟨0, by simp⟩))
  dsimp [cocoreModelPoint]
  rw [negPart_cellMap_smul (le_rfl : m + 1 ≤ m + 1)]
  rw [recombine_top]
  congr 1
  rw [show 2 * ε + r ^ 2 * ‖(0 : EuclideanSpace ℝ (Fin (m + 1 - (m + 1))))‖ ^ 2 = 2 * ε by
    simp]
  simp

theorem topHandleEmbedding_injective {m : ℕ} (c ε : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) (m + 1) (le_rfl : m + 1 ≤ m + 1) c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε) ≤ data.R) :
    Function.Injective (topHandleEmbedding c ε data) := by
  intro x y h
  have hχ : data.χ ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1)))) =
      data.χ ((Real.sqrt (2 * ε)) • (y : EuclideanSpace ℝ (Fin (m + 1)))) := by
    simpa [topHandleEmbedding] using h
  have hnormb : ∀ z : ClosedCell (m + 1),
      morseNorm (m + 1) ((Real.sqrt (2 * ε)) • (z : EuclideanSpace ℝ (Fin (m + 1)))) ≤ data.R := by
    intro z
    exact le_trans (morseNorm_top_smul ε z) hεr
  have hsrc_x : ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1))) : MorseModel (m + 1)) ∈
      data.χ.source :=
    data.closedBall_subset_source _ (hnormb x)
  have hsrc_y : ((Real.sqrt (2 * ε)) • (y : EuclideanSpace ℝ (Fin (m + 1))) : MorseModel (m + 1)) ∈
      data.χ.source :=
    data.closedBall_subset_source _ (hnormb y)
  have hy : ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1))) : MorseModel (m + 1)) =
      ((Real.sqrt (2 * ε)) • (y : EuclideanSpace ℝ (Fin (m + 1))) : MorseModel (m + 1)) :=
    data.χ.injOn hsrc_x hsrc_y hχ
  have hsqrt : Real.sqrt (2 * ε) ≠ 0 := by
    exact Real.sqrt_ne_zero'.mpr (by positivity)
  apply Subtype.ext
  have hf : ((x : EuclideanSpace ℝ (Fin (m + 1))).ofLp) =
      ((y : EuclideanSpace ℝ (Fin (m + 1))).ofLp) :=
    (smul_right_injective (Fin (m + 1) → ℝ) (r := Real.sqrt (2 * ε)) hsqrt) hy
  ext i
  exact congrFun hf i

theorem contMDiff_topHandleEmbedding {m : ℕ} (c ε : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) (m + 1) (le_rfl : m + 1 ≤ m + 1) c I f)
    (hεr : Real.sqrt (2 * ε) ≤ data.R)
    (hRltR' : data.R < data.smoothRadius)
    [NeZero (m + 1)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin (((m + 1 - 1) + 1)))) _ _
      (EuclideanHalfSpace ((m + 1 - 1) + 1)) _ (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1))
      (ClosedCell (m + 1)) _ (closedCellChartedSpace (m + 1))
      (MorseModel (m + 1)) _ _ H _ I M _ _
      (⊤ : ℕ∞)
      (topHandleEmbedding c ε data) := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace ((m + 1 - 1) + 1)) (ClosedCell (m + 1)) :=
    closedCellChartedSpace (m + 1)
  have hrecomb : ContMDiff (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1))
      (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun x : ClosedCell (m + 1) =>
        ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1))) : MorseModel (m + 1))) := by
    exact closedCellContMDiff_of
      (F := fun q : EuclideanSpace ℝ (Fin (m + 1)) =>
        ((Real.sqrt (2 * ε)) • q : MorseModel (m + 1)))
      (by fun_prop)
  have hrecombOn : ContMDiffOn (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1))
      (𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun x : ClosedCell (m + 1) =>
        ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1))) : MorseModel (m + 1)))
      Set.univ := by
    rw [contMDiffOn_univ]
    exact hrecomb
  have hball : ∀ x : ClosedCell (m + 1),
      ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1))) : MorseModel (m + 1)) ∈
      Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    intro x
    have hnormb : morseNorm (m + 1)
        ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1)))) ≤ data.R := by
      exact le_trans (morseNorm_top_smul ε x) hεr
    have hlt : ‖((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1))) : MorseModel (m + 1))‖ < data.smoothRadius :=
      lt_of_le_of_lt (morseNorm_piNorm_le
        ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1)))))
        (lt_of_le_of_lt hnormb hRltR')
    simpa [Metric.mem_ball, dist_eq_norm] using hlt
  have hχ : ContMDiffOn (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1))
      I (⊤ : ℕ∞)
      (fun x : ClosedCell (m + 1) =>
        data.χ ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1))))) Set.univ := by
    refine data.contMDiffOn.comp hrecombOn ?_
    intro x hx
    exact hball x
  have hχ' : ContMDiff (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1))
      I (⊤ : ℕ∞)
      (fun x : ClosedCell (m + 1) =>
        data.χ ((Real.sqrt (2 * ε)) • (x : EuclideanSpace ℝ (Fin (m + 1))))) := by
    rw [← contMDiffOn_univ]
    exact hχ
  exact hχ'.congr (by intro x; rfl)

theorem isClosedEmbedding_topHandleEmbedding {m : ℕ} (c ε : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
    [T2Space M] {f : M → ℝ}
    (data : MorseChart (m + 1) (m + 1) (le_rfl : m + 1 ≤ m + 1) c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε) ≤ data.R)
    (hRltR' : data.R < data.smoothRadius)
    [NeZero (m + 1)] :
    Topology.IsClosedEmbedding (topHandleEmbedding c ε data) := by
  let _ : ChartedSpace (EuclideanHalfSpace ((m + 1 - 1) + 1)) (ClosedCell (m + 1)) :=
    closedCellChartedSpace (m + 1)
  exact (contMDiff_topHandleEmbedding c ε data hεr hRltR').continuous.isClosedEmbedding
    (topHandleEmbedding_injective c ε data hε hεr)

theorem morse_smooth_handle_attachment {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    (I : ModelWithCorners ℝ (MorseModel (m + 1)) H) [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hδ : r ^ 2 / 2 < δ)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hRltR' : data.R < data.smoothRadius)
    (hreg : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v)
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε) (c + δ),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    [NeZero k] [NeZero (m + 1 - k)] :
    ∃ φ : StandardHandle k (m + 1 - k) → M,
      φ = handleEmbedding hk c ε r data ∧
      @ContMDiff ℝ _
        (EuclideanSpace ℝ (Fin ((k - 1) + 1)) × EuclideanSpace ℝ (Fin (((m + 1 - k - 1) + 1)))) _ _
        (ModelProd (EuclideanHalfSpace ((k - 1) + 1)) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) _
        ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
          (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
        (StandardHandle k (m + 1 - k)) _ (standardHandleChartedSpace k (m + 1 - k))
        (MorseModel (m + 1)) _ _ H _ I M _ _
        (⊤ : ℕ∞)
        φ ∧
      Topology.IsClosedEmbedding φ ∧
      (∀ p : StandardHandle k (m + 1 - k),
        f (φ p) = morseNormalForm hk c (modelHandleMap hk ε r p)) ∧
      (∀ p : AttachingRegion k (m + 1 - k),
        φ (attachingInclusion k (m + 1 - k) p) =
          (cocoreAttachingEmbedding hk c ε r data hε hεr p).1) ∧
      (∀ p : StandardHandle k (m + 1 - k), φ p ∈ sublevel f (c + r ^ 2 / 2)) ∧
      (∀ p : StandardHandle k (m + 1 - k),
        φ p ∈ sublevel f (c - ε) ↔ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 1) ∧
      Topology.IsClosedEmbedding (handleCollarMap hk c ε r data hε hεr v hcomplete) ∧
      (∀ q : AttachingRegion k (m + 1 - k) × Set.Icc (0 : ℝ) 1,
        f (handleCollarMap hk c ε r data hε hεr v hcomplete q) =
          c - ε + r ^ 2 * (1 - (q.2 : ℝ)) / 2) ∧
      (∀ q : AttachingRegion k (m + 1 - k) × Set.Icc (0 : ℝ) 1,
        handleCollarMap hk c ε r data hε hεr v hcomplete q ∈ sublevel f (c - ε) ↔
          (q.2 : ℝ) = 1) := by
  refine ⟨handleEmbedding hk c ε r data, rfl, ?_, ?_⟩
  · exact contMDiff_handleEmbedding hk c ε r data hε hεr hRltR'
  constructor
  · exact isClosedEmbedding_handleEmbedding hk c ε r data hε hr hεr hRltR'
  constructor
  · intro p
    exact handleEmbedding_f_value hk c ε r data (le_of_lt hε) hεr p
  constructor
  · intro p
    exact handleEmbedding_attachingRegion hk c ε r data hε hεr p
  constructor
  · intro p
    exact handleEmbedding_mem_sublevel hk c ε r (c + r ^ 2 / 2) data (le_of_lt hε) hεr
      (le_rfl : c + r ^ 2 / 2 ≤ c + r ^ 2 / 2) p
  constructor
  · intro p
    exact handleEmbedding_mem_lower_iff hk c ε r data hε hεr p
  constructor
  · exact isClosedEmbedding_handleCollarMap hk c ε r δ data hε hr hεr hRltR' hδ hf hreg
      v hv hsupp hdfOn hrate hcomplete
  constructor
  · intro q
    exact handleCollarMap_value hk c ε r δ data hε hεr hδ hf v hdfOn hrate hcomplete q
  · intro q
    exact handleCollarMap_mem_lower_iff hk c ε r δ data hε hr hεr hδ hf v hdfOn hrate hcomplete q

theorem morse_smooth_handle_attachment_zero {m : ℕ} (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    (I : ModelWithCorners ℝ (MorseModel (m + 1)) H) (f : M → ℝ)
    (data : MorseChart (m + 1) 0 (Nat.zero_le (m + 1)) c I f)
    (hε : 0 < ε) (hr : r ≠ 0)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hRltR' : data.R < data.smoothRadius)
    [NeZero (m + 1)] :
    ∃ φ : StandardHandle 0 (m + 1) → M,
      φ = handleEmbedding (Nat.zero_le (m + 1)) c ε r data ∧
      @ContMDiff ℝ _
        (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (((m + 1 - 1) + 1)))) _ _
        (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace ((m + 1 - 1) + 1))) _
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1)))
        (StandardHandle 0 (m + 1)) _ (standardHandleZeroChartedSpace (m + 1))
        (MorseModel (m + 1)) _ _ H _ I M _ _
        (⊤ : ℕ∞)
        φ ∧
      Topology.IsClosedEmbedding φ ∧
      (∀ p : StandardHandle 0 (m + 1),
        f (φ p) = morseNormalForm (Nat.zero_le (m + 1)) c (modelHandleMap (Nat.zero_le (m + 1)) ε r p)) ∧
      (∀ p : AttachingRegion 0 (m + 1),
        φ (attachingInclusion 0 (m + 1) p) =
          (cocoreAttachingEmbedding (Nat.zero_le (m + 1)) c ε r data hε hεr p).1) ∧
      (∀ p : StandardHandle 0 (m + 1), φ p ∈ sublevel f (c + r ^ 2 / 2)) ∧
      (∀ p : StandardHandle 0 (m + 1),
        φ p ∈ sublevel f (c - ε) ↔ ‖(p.1 : EuclideanSpace ℝ (Fin 0))‖ = 1) := by
  refine ⟨handleEmbedding (Nat.zero_le (m + 1)) c ε r data, rfl, ?_, ?_⟩
  · exact contMDiff_zeroHandleEmbedding c ε r data hε hεr hRltR'
  constructor
  · exact isClosedEmbedding_zeroHandleEmbedding c ε r data hε hr hεr hRltR'
  constructor
  · intro p
    exact handleEmbedding_f_value (Nat.zero_le (m + 1)) c ε r data (le_of_lt hε) hεr p
  constructor
  · intro p
    rcases p with ⟨u, w⟩
    have hu : (u : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
    have hn : ‖(u : EuclideanSpace ℝ (Fin 0))‖ = 1 := u.2
    rw [hu] at hn
    norm_num at hn
  constructor
  · intro p
    exact handleEmbedding_mem_sublevel (Nat.zero_le (m + 1)) c ε r (c + r ^ 2 / 2) data (le_of_lt hε) hεr
      (le_rfl : c + r ^ 2 / 2 ≤ c + r ^ 2 / 2) p
  · intro p
    exact handleEmbedding_mem_lower_iff (Nat.zero_le (m + 1)) c ε r data hε hεr p

theorem morse_smooth_handle_attachment_top {m : ℕ} (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    (I : ModelWithCorners ℝ (MorseModel (m + 1)) H) (f : M → ℝ)
    (data : MorseChart (m + 1) (m + 1) (le_rfl : m + 1 ≤ m + 1) c I f)
    (hε : 0 < ε)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hRltR' : data.R < data.smoothRadius)
    [NeZero (m + 1)] :
    ∃ φ : ClosedCell (m + 1) → M,
      φ = topHandleEmbedding c ε data ∧
      @ContMDiff ℝ _
        (EuclideanSpace ℝ (Fin (((m + 1 - 1) + 1)))) _ _
        (EuclideanHalfSpace ((m + 1 - 1) + 1)) _ (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1))
        (ClosedCell (m + 1)) _ (closedCellChartedSpace (m + 1))
        (MorseModel (m + 1)) _ _ H _ I M _ _
        (⊤ : ℕ∞)
        φ ∧
      Topology.IsClosedEmbedding φ ∧
      (∀ x : ClosedCell (m + 1),
        f (φ x) = c - ε * ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2) ∧
      (∀ u : CellBoundary (m + 1),
        φ (cellBoundaryInclusion (m + 1) u) =
          (cocoreAttachingEmbedding (le_rfl : m + 1 ≤ m + 1) c ε r data hε hεr
            (u, ⟨0, by simp⟩)).1) ∧
      (∀ x : ClosedCell (m + 1), φ x ∈ sublevel f (c + r ^ 2 / 2)) ∧
      (∀ x : ClosedCell (m + 1),
        φ x ∈ sublevel f (c - ε) ↔ ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1) := by
  have hεr' : Real.sqrt (2 * ε) ≤ data.R := by
    exact le_trans (Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg r])) hεr
  refine ⟨topHandleEmbedding c ε data, rfl, ?_, ?_⟩
  · exact contMDiff_topHandleEmbedding c ε data hεr' hRltR'
  constructor
  · exact isClosedEmbedding_topHandleEmbedding c ε data hε hεr' hRltR'
  constructor
  · intro x
    exact topHandleEmbedding_f_value c ε data (le_of_lt hε) hεr' x
  constructor
  · intro u
    exact topHandleEmbedding_attachingRegion c ε r data hε hεr u
  constructor
  · intro x
    exact topHandleEmbedding_mem_sublevel c ε (c + r ^ 2 / 2) data (le_of_lt hε) hεr'
      (by nlinarith only [sq_nonneg r]) x
  · intro x
    exact topHandleEmbedding_mem_lower_iff c ε data hε hεr' x

theorem handleEmbedding_continuous {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R) :
    Continuous (handleEmbedding hk c ε r data) := by
  have hproj : Continuous (fun p : StandardHandle k (n - k) =>
      ((p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
    fun_prop
  have hmmap : Continuous (fun p : StandardHandle k (n - k) =>
      (modelHandleMap hk ε r p : MorseModel n)) := by
    have h := (modelHandleMap_contDiff hk r ε hε).continuous.comp hproj
    exact h.congr (fun p => by rfl)
  have hmap : Set.MapsTo (fun p : StandardHandle k (n - k) =>
      (modelHandleMap hk ε r p : MorseModel n)) Set.univ data.χ.source := by
    intro p hp
    exact data.closedBall_subset_source (modelHandleMap hk ε r p)
      (le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) p) hεr)
  have hcontOn : ContinuousOn (fun p : StandardHandle k (n - k) =>
      data.χ (modelHandleMap hk ε r p)) Set.univ :=
    data.χ.continuousOn_toFun.comp hmmap.continuousOn hmap
  change Continuous (fun p : StandardHandle k (n - k) => data.χ (modelHandleMap hk ε r p))
  exact (continuousOn_univ.mp hcontOn)

noncomputable def handleAttachingMap {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R) :
    C(CellBoundary k, SublevelSpace f (c - ε)) :=
  ContinuousMap.mk
    (fun u : CellBoundary k =>
      ⟨handleEmbedding hk c ε r data
        (attachingInclusion k (n - k) (attachingSphereInclusionAttachingRegion k (n - k) u)), by
        exact (handleEmbedding_mem_lower_iff hk c ε r data hε hεr
          (attachingInclusion k (n - k) (attachingSphereInclusionAttachingRegion k (n - k) u))).2 u.2⟩)
    (by
      have hcont : Continuous (fun u : CellBoundary k =>
          handleEmbedding hk c ε r data
            (attachingInclusion k (n - k) (attachingSphereInclusionAttachingRegion k (n - k) u))) := by
        have hinc : Continuous (fun u : CellBoundary k =>
            (attachingInclusion k (n - k) (attachingSphereInclusionAttachingRegion k (n - k) u) :
              StandardHandle k (n - k))) := by
          dsimp [attachingInclusion, attachingSphereInclusionAttachingRegion]
          have hb : Continuous (cellBoundaryInclusion k) := by
            exact Continuous.subtype_mk continuous_subtype_val (by intro x; exact le_of_eq x.2)
          exact hb.prodMk continuous_const
        exact (handleEmbedding_continuous hk c ε r data hε hεr).comp hinc
      exact Continuous.subtype_mk hcont (by
        intro u
        exact (handleEmbedding_mem_lower_iff hk c ε r data hε hεr
          (attachingInclusion k (n - k) (attachingSphereInclusionAttachingRegion k (n - k) u))).2 u.2))

theorem handleAttachingMap_spine {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : M → ℝ}
    (data : MorseChart n k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (u : CellBoundary k) :
    (handleAttachingMap hk c ε r data hε hεr u).1 =
      (cocoreAttachingEmbedding hk c ε r data hε hεr (u, closedCellCenter (n - k))).1 := by
  change handleEmbedding hk c ε r data
    (attachingInclusion k (n - k) (attachingSphereInclusionAttachingRegion k (n - k) u)) =
    (cocoreAttachingEmbedding hk c ε r data hε hεr (u, closedCellCenter (n - k))).1
  simpa [attachingSphereInclusionAttachingRegion, attachingInclusion] using
    (handleEmbedding_attachingRegion hk c ε r data hε hεr (u, closedCellCenter (n - k)))

/-! ## The attaching embedding and the adjunction space -/

noncomputable def morseAttachingEmbedding {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R) :
    AttachingRegion k (m + 1 - k) → SublevelSpace f (c - ε) :=
  fun p => ⟨(cocoreAttachingEmbedding hk c ε r data hε hεr p).1,
    le_of_eq (cocoreAttachingEmbedding_value hk c ε r data hε hεr p)⟩

theorem morseAttachingEmbedding_value {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (p : AttachingRegion k (m + 1 - k)) :
    f (morseAttachingEmbedding hk c ε r data hε hεr p).1 = c - ε := by
  dsimp [morseAttachingEmbedding]
  exact cocoreAttachingEmbedding_value hk c ε r data hε hεr p

theorem morseAttachingEmbedding_eq_handleEmbedding {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (a : AttachingRegion k (m + 1 - k)) :
    (morseAttachingEmbedding hk c ε r data hε hεr a : M) =
      handleEmbedding hk c ε r data (attachingInclusion k (m + 1 - k) a) := by
  dsimp [morseAttachingEmbedding]
  exact (handleEmbedding_attachingRegion hk c ε r data hε hεr a).symm

theorem morseAttachingEmbedding_injective {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R) :
    Function.Injective (morseAttachingEmbedding hk c ε r data hε hεr) := by
  intro p q h
  have h' : (cocoreAttachingEmbedding hk c ε r data hε hεr p).1 =
      (cocoreAttachingEmbedding hk c ε r data hε hεr q).1 := by
    change (morseAttachingEmbedding hk c ε r data hε hεr p).1 =
      (morseAttachingEmbedding hk c ε r data hε hεr q).1
    exact congrArg Subtype.val h
  exact cocoreAttachingEmbedding_injective hk c ε r data hε hr hεr (Subtype.ext h')

theorem contMDiff_morseAttachingEmbedding {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    [NeZero k] [NeZero (m + 1 - k)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin ((m + 1 - k - 1) + 1))) _ _
      (ModelProd (EuclideanSpace ℝ (Fin (k - 1))) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) _
      ((𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      (AttachingRegion k (m + 1 - k)) _ (attachingRegionChartedSpace k (m + 1 - k))
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (SublevelSpace f (c - ε)) _
      (manifoldSublevelChartedSpace I f (c - ε) hf hreg)
      (⊤ : ℕ∞)
      (morseAttachingEmbedding hk c ε r data hε hεr) := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m) (SublevelSpace f (c - ε)) :=
    manifoldSublevelChartedSpace I f (c - ε) hf hreg
  let _ : ChartedSpace (MorseModel m) (LevelSetSpace f (c - ε)) :=
    manifoldLevelSetChartedSpace I f (c - ε) hf hreg
  have hφ₀ : @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin ((m + 1 - k - 1) + 1))) _ _
      (ModelProd (EuclideanSpace ℝ (Fin (k - 1))) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) _
      ((𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      (AttachingRegion k (m + 1 - k)) _ (attachingRegionChartedSpace k (m + 1 - k))
      (MorseModel m) _ _ (MorseModel m) _
      (𝓘(ℝ, MorseModel m)) (LevelSetSpace f (c - ε)) _
      (manifoldLevelSetChartedSpace I f (c - ε) hf hreg)
      (⊤ : ℕ∞)
      (cocoreAttachingEmbedding hk c ε r data hε hεr) :=
    contMDiff_cocoreAttachingEmbedding hk c ε r data hε hεr hεr' hf hreg
  have hinc : ContMDiff (𝓘(ℝ, MorseModel m)) (morseModelWithCornersHalfSpace m)
      (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : LevelSetSpace f (c - ε) =>
        (⟨x.1, (le_of_eq x.2 : f x.1 ≤ c - ε)⟩ : SublevelSpace f (c - ε))) :=
    contMDiff_levelSetSublevelInclusion (I := I) f (c - ε) hf hreg
  have hcomp := hinc.comp hφ₀
  refine hcomp.congr ?_
  intro p
  apply Subtype.ext
  rfl

theorem isClosedEmbedding_morseAttachingEmbedding {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    [NeZero k] [NeZero (m + 1 - k)] :
    Topology.IsClosedEmbedding (morseAttachingEmbedding hk c ε r data hε hεr) := by
  let _ : ChartedSpace (MorseHalfSpace m) (SublevelSpace f (c - ε)) :=
    manifoldSublevelChartedSpace I f (c - ε) hf hreg
  exact (contMDiff_morseAttachingEmbedding hk c ε r data hε hεr hεr' hf hreg).continuous.isClosedEmbedding
    (morseAttachingEmbedding_injective hk c ε r data hε hr hεr)

structure MorseSmoothAttachingEmbedding {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    [NeZero k] [NeZero (m + 1 - k)] where
  toFun : AttachingRegion k (m + 1 - k) → SublevelSpace f (c - ε)
  contMDiff : @ContMDiff ℝ _
    (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin ((m + 1 - k - 1) + 1))) _ _
    (ModelProd (EuclideanSpace ℝ (Fin (k - 1))) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) _
    ((𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
    (AttachingRegion k (m + 1 - k)) _ (attachingRegionChartedSpace k (m + 1 - k))
    (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
    (morseModelWithCornersHalfSpace m) (SublevelSpace f (c - ε)) _
    (manifoldSublevelChartedSpace I f (c - ε) hf hreg)
    (⊤ : ℕ∞)
    toFun
  injective : Function.Injective toFun
  closedEmbedding : Topology.IsClosedEmbedding toFun
  boundary : ∀ p : AttachingRegion k (m + 1 - k), f (toFun p).1 = c - ε

noncomputable def morseSmoothAttachingEmbedding {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    [NeZero k] [NeZero (m + 1 - k)] :
    MorseSmoothAttachingEmbedding hk c ε r data hε hεr hεr' hf hreg :=
  { toFun := morseAttachingEmbedding hk c ε r data hε hεr
    contMDiff := contMDiff_morseAttachingEmbedding hk c ε r data hε hεr hεr' hf hreg
    injective := morseAttachingEmbedding_injective hk c ε r data hε hr hεr
    closedEmbedding := isClosedEmbedding_morseAttachingEmbedding hk c ε r data hε hr hεr hεr' hf hreg
    boundary := morseAttachingEmbedding_value hk c ε r data hε hεr }

noncomputable def morseHandleAdjunctionHomeoUnion {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hcont : Continuous f) :
    Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε hεr) ≃ₜ
      {x : M // x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)} :=
  Handle.adjunctionHomeomorphUnionImage
    (φ := morseAttachingEmbedding hk c ε r data hε hεr)
    (c := handleEmbedding hk c ε r data)
    (morseAttachingEmbedding_eq_handleEmbedding hk c ε r data hε hεr)
    (handleEmbedding_injective hk c ε r data hε hr hεr)
    (handleEmbedding_continuous hk c ε r data hε hεr)
    (by
      rw [Set.disjoint_left]
      intro y hys hyt
      rcases hys with ⟨p, hp, hpy⟩
      have hiff := (handleEmbedding_mem_lower_iff hk c ε r data hε hεr p).mp (by
        simpa [hpy] using hyt)
      have hreg : p ∈ attachingRegion k (m + 1 - k) := by
        dsimp [attachingRegion]
        exact hiff
      exact hp.2 hreg)
    (by
      exact isClosed_Iic.preimage hcont)

theorem morseHandleAdjunctionHomeoUnion_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hcont : Continuous f) (x : SublevelSpace f (c - ε)) :
    morseHandleAdjunctionHomeoUnion hk c ε r data hε hr hεr hcont
      (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr) x) =
      ⟨x.1, Or.inl x.2⟩ := by
  exact Handle.adjunctionHomeomorphUnionImage_lower
    (φ := morseAttachingEmbedding hk c ε r data hε hεr)
    (c := handleEmbedding hk c ε r data)
    (morseAttachingEmbedding_eq_handleEmbedding hk c ε r data hε hεr)
    (handleEmbedding_injective hk c ε r data hε hr hεr)
    (handleEmbedding_continuous hk c ε r data hε hεr)
    (by
      rw [Set.disjoint_left]
      intro y hys hyt
      rcases hys with ⟨p, hp, hpy⟩
      have hiff := (handleEmbedding_mem_lower_iff hk c ε r data hε hεr p).mp (by
        simpa [hpy] using hyt)
      have hreg : p ∈ attachingRegion k (m + 1 - k) := by
        dsimp [attachingRegion]
        exact hiff
      exact hp.2 hreg)
    (by
      exact isClosed_Iic.preimage hcont) x

theorem morseHandleAdjunctionHomeoUnion_cell {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hcont : Continuous f) (d : StandardHandle k (m + 1 - k)) :
    morseHandleAdjunctionHomeoUnion hk c ε r data hε hr hεr hcont
      (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr) d) =
      ⟨handleEmbedding hk c ε r data d, Or.inr ⟨d, rfl⟩⟩ := by
  exact Handle.adjunctionHomeomorphUnionImage_cell
    (φ := morseAttachingEmbedding hk c ε r data hε hεr)
    (c := handleEmbedding hk c ε r data)
    (morseAttachingEmbedding_eq_handleEmbedding hk c ε r data hε hεr)
    (handleEmbedding_injective hk c ε r data hε hr hεr)
    (handleEmbedding_continuous hk c ε r data hε hεr)
    (by
      rw [Set.disjoint_left]
      intro y hys hyt
      rcases hys with ⟨p, hp, hpy⟩
      have hiff := (handleEmbedding_mem_lower_iff hk c ε r data hε hεr p).mp (by
        simpa [hpy] using hyt)
      have hreg : p ∈ attachingRegion k (m + 1 - k) := by
        dsimp [attachingRegion]
        exact hiff
      exact hp.2 hreg)
    (by
      exact isClosed_Iic.preimage hcont) d

end ManifoldCellAttachment

end
end DifferentialGeometry.Topology.Morse
