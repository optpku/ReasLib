/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.BoxIntegral.Riemann
public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Lebesgue's criterion for Riemann integrability

A bounded real function on a nondegenerate closed interval is Riemann integrable
in the one-dimensional box model exactly when it is continuous within the interval
almost everywhere for Lebesgue measure. The necessity proof uses retagging estimates
to show that each fixed positive oscillation threshold defines a null set.

Riemann integrability also implies Lebesgue integrability and equality of the
Riemann box integral with both the interval integral and the closed-interval set
integral. In particular, a strictly positive Riemann integrable function on the
unit interval has positive integral.
-/

public section

open MeasureTheory intervalIntegral
open scoped BigOperators ENNReal NNReal Topology

namespace BoxIntegral

/-- Transport the set integral over the one-dimensional `Fin 1` box model
to the ordinary set integral over the corresponding real interval. -/
private lemma setIntegral_Icc_funUnique_eq {f : ℝ → ℝ} {a b : ℝ} :
    (∫ x in Set.Icc ![a] ![b], f (x 0) ∂volume) = ∫ x in Set.Icc a b, f x ∂volume := by
  let g : (Fin 1 → ℝ) → ℝ := fun x ↦ f (x 0)
  have h_transport : ∀ (u v : Fin 1 → ℝ) (h : (Fin 1 → ℝ) → ℝ),
      ∫ x in Set.Icc u v, h x ∂volume = ∫ x in Set.Icc (u 0) (v 0), h (fun _ ↦ x) ∂volume :=
    fun u v h ↦ by
      -- The measurable equivalence `Fin 1 → ℝ ≃ᵐ ℝ` preserves volume and sends `Icc u v` to the
      -- real interval `Icc (u 0) (v 0)`.
      convert!
        (((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm _).setIntegral_preimage_emb
          (MeasurableEquiv.measurableEmbedding _) h _).symm
      exact ((OrderIso.funUnique (Fin 1) ℝ).symm.preimage_Icc u v).symm
  simpa [g] using h_transport ![a] ![b] g

/-- Transport the set integral over the one-dimensional `Fin 1` open box
model to the ordinary set integral over the corresponding half-open real interval. -/
private lemma setIntegral_Ioc_funUnique_eq {f : ℝ → ℝ} {a b : ℝ} :
    (∫ x in Set.Ioc ![a] ![b], f (x 0) ∂volume) = ∫ x in Set.Ioc a b, f x ∂volume := by
  let g : (Fin 1 → ℝ) → ℝ := fun x ↦ f (x 0)
  have h_transport : ∀ (u v : Fin 1 → ℝ) (h : (Fin 1 → ℝ) → ℝ),
      ∫ x in Set.Ioc u v, h x ∂volume = ∫ x in Set.Ioc (u 0) (v 0), h (fun _ ↦ x) ∂volume :=
    fun u v h ↦ by
      -- The unique-coordinate measurable equivalence also transports half-open intervals.
      convert!
        (((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm _).setIntegral_preimage_emb
          (MeasurableEquiv.measurableEmbedding _) h _).symm
      exact ((OrderIso.funUnique (Fin 1) ℝ).symm.preimage_Ioc u v).symm
  simpa [g] using h_transport ![a] ![b] g

/-- Transport Lebesgue integrability between the one-dimensional `Fin 1`
box model and the ordinary real interval. -/
private lemma integrableOn_Icc_funUnique_iff {f : ℝ → ℝ} {a b : ℝ} :
    IntegrableOn (fun x : Fin 1 → ℝ ↦ f (x 0)) (Set.Icc ![a] ![b]) volume ↔
      IntegrableOn f (Set.Icc a b) volume := by
  let e : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
  have he : MeasurableEmbedding e :=
    MeasurableEquiv.measurableEmbedding (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have himage : e '' Set.Icc ![a] ![b] = Set.Icc a b := by
    -- The unique coordinate identifies the `Fin 1` interval with the ordinary real interval.
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [Set.mem_Icc, Pi.le_def] using hx
    · intro hy
      refine ⟨fun _ ↦ y, ?_, rfl⟩
      simpa [Set.mem_Icc, Pi.le_def] using hy
  -- Apply measure-preserving transport along the unique-coordinate equivalence.
  simpa [e, himage, Function.comp_def] using
    (hp.integrableOn_image he (f := f) (s := Set.Icc ![a] ![b])).symm

/-- Transport Lebesgue integrability between the one-dimensional `Fin 1`
open box model and the ordinary real half-open interval. -/
private lemma integrableOn_Ioc_funUnique_iff {f : ℝ → ℝ} {a b : ℝ} :
    IntegrableOn (fun x : Fin 1 → ℝ ↦ f (x 0)) (Set.Ioc ![a] ![b]) volume ↔
      IntegrableOn f (Set.Ioc a b) volume := by
  let e : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
  have he : MeasurableEmbedding e :=
    MeasurableEquiv.measurableEmbedding (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have himage : e '' Set.Ioc ![a] ![b] = Set.Ioc a b := by
    -- The unique coordinate identifies the `Fin 1` half-open interval with the ordinary one.
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : (a ≤ x 0 ∧ a < x 0) ∧ x 0 ≤ b := by
        simpa [e, Set.mem_Ioc, Pi.lt_def, Pi.le_def] using hx
      exact ⟨hx'.1.2, hx'.2⟩
    · intro hy
      refine ⟨fun _ ↦ y, ?_, rfl⟩
      have hy' : (a ≤ y ∧ a < y) ∧ y ≤ b := ⟨⟨hy.1.le, hy.1⟩, hy.2⟩
      simpa [e, Set.mem_Ioc, Pi.lt_def, Pi.le_def] using hy'
  -- Apply the same measure-preserving transport as in the closed-interval case.
  simpa [e, himage, Function.comp_def] using
    (hp.integrableOn_image he (f := f) (s := Set.Ioc ![a] ![b])).symm

/-- Replace the tag of a chosen box by a point of the ambient closed hull, keeping
the underlying prepartition fixed. -/
private def retaggedAt {ι : Type*} [Fintype ι] [DecidableEq (Box ι)] {I : Box ι}
    (π : TaggedPrepartition I) {J : Box ι} (x : ι → ℝ) (hxI : x ∈ Box.Icc I) :
    TaggedPrepartition I :=
  { toPrepartition := π.toPrepartition
    tag := Function.update π.tag J x
    tag_mem_Icc := fun K ↦ by
      by_cases hK : K = J
      · subst hK
        simpa [Function.update_self] using hxI
      · simpa [Function.update_of_ne hK] using π.tag_mem_Icc K }

/-- Away from the retagged box, `retaggedAt` keeps the original tags. -/
private lemma retaggedAt_tag_of_ne {ι : Type*} [Fintype ι] [DecidableEq (Box ι)] {I : Box ι}
    (π : TaggedPrepartition I) {J K : Box ι} {x : ι → ℝ} {hxI : x ∈ Box.Icc I} (hK : K ≠ J) :
    (retaggedAt π (J := J) x hxI).tag K = π.tag K := by
  simp [retaggedAt, Function.update_of_ne hK]

/-- On the chosen box, `retaggedAt` replaces the old tag by the new one. -/
private lemma retaggedAt_tag_self {ι : Type*} [Fintype ι] [DecidableEq (Box ι)] {I : Box ι}
    (π : TaggedPrepartition I) {J : Box ι} {x : ι → ℝ} {hxI : x ∈ Box.Icc I} :
    (retaggedAt π (J := J) x hxI).tag J = x := by
  simp [retaggedAt]

/-- Retagging a single box changes the integral sum exactly by that
single-box contribution. -/
private lemma integralSum_retaggedAt_sub_eq {ι : Type*} [Fintype ι] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [DecidableEq (Box ι)] {I : Box ι} (π : TaggedPrepartition I) {J : Box ι} (hJ : J ∈ π)
    {f : (ι → ℝ) → E} {vol : ι →ᵇᵃ E →L[ℝ] F} {x : ι → ℝ} {hxI : x ∈ Box.Icc I} :
    integralSum f vol (retaggedAt π (J := J) x hxI) - integralSum f vol π =
      vol J (f x - f (π.tag J)) := by
  -- Rewrite both sums over the same underlying boxes and isolate the unique box whose tag changed.
  simp only [integralSum, retaggedAt]
  rw [← Finset.sum_sub_distrib]
  have h_single :
      ∑ K ∈ π.boxes,
        (vol K (f ((retaggedAt π (J := J) x hxI).tag K)) - vol K (f (π.tag K))) =
        vol J (f ((retaggedAt π (J := J) x hxI).tag J)) - vol J (f (π.tag J)) := by
    refine Finset.sum_eq_single_of_mem J hJ ?_
    · intro K hK hKJ
      rw [retaggedAt_tag_of_ne π (J := J) (K := K) (x := x) (hxI := hxI) hKJ]
      simp
  calc
    ∑ K ∈ π.boxes,
        (vol K (f ((retaggedAt π (J := J) x hxI).tag K)) - vol K (f (π.tag K))) =
        vol J (f ((retaggedAt π (J := J) x hxI).tag J)) - vol J (f (π.tag J)) := h_single
    _ = vol J (f x) - vol J (f (π.tag J)) := by
      rw [retaggedAt_tag_self π (J := J) (x := x) (hxI := hxI)]
    _ = vol J (f x - f (π.tag J)) := by rw [(vol J).map_sub]

/-- If a tagged prepartition is subordinate to the constant radius
`r / 2`, then retagging one box by another point of the same box keeps it subordinate to the
constant radius `r`. -/
private lemma retaggedAt_isSubordinate_const {ι : Type*} [Fintype ι] [DecidableEq (Box ι)]
    {I : Box ι} (π : TaggedPrepartition I) {J : Box ι} (hJ : J ∈ π) {r : ℝ} (hr : 0 < r)
    (hr2 : 0 < r / 2) (hsub : π.IsSubordinate (fun _ : ι → ℝ ↦ ⟨r / 2, hr2⟩)) {x : ι → ℝ}
    (hx : x ∈ Box.Icc J) (hxI : x ∈ Box.Icc I) :
    (retaggedAt π (J := J) x hxI).IsSubordinate (fun _ : ι → ℝ ↦ ⟨r, hr⟩) := by
  -- On the modified box, use the triangle inequality inside the old `r / 2`-ball.
  intro K hK y hy
  by_cases hKJ : K = J
  · subst K
    rw [retaggedAt_tag_self π (J := J) (x := x) (hxI := hxI), Metric.mem_closedBall]
    have hy' : dist y (π.tag J) ≤ r / 2 := by
      exact Metric.mem_closedBall.1 (hsub J hJ hy)
    have hx' : dist (π.tag J) x ≤ r / 2 := by
      simpa [dist_comm] using Metric.mem_closedBall.1 (hsub J hJ hx)
    calc
      dist y x ≤ dist y (π.tag J) + dist (π.tag J) x := dist_triangle _ _ _
      _ ≤ r / 2 + r / 2 := add_le_add hy' hx'
      _ = r := by ring
  · rw [retaggedAt_tag_of_ne π (J := J) (K := K) (x := x) (hxI := hxI) hKJ]
    exact Metric.mem_closedBall.2 <|
      le_trans (Metric.mem_closedBall.1 (hsub K hK hy)) (by linarith)

/-- For the Riemann filter, retagging one box by another point of that
box preserves membership in the base set once the common constant radius is doubled. -/
private lemma retaggedAt_memBaseSet_riemann_of_const {ι : Type*} [Fintype ι]
    [DecidableEq (Box ι)] {I : Box ι}
    {c : NNReal} (π : TaggedPrepartition I) {J : Box ι} (hJ : J ∈ π) {r : ℝ} (hr : 0 < r)
    (hr2 : 0 < r / 2)
    (hπ :
      IntegrationParams.Riemann.MemBaseSet I c (fun _ : ι → ℝ ↦ ⟨r / 2, hr2⟩) π)
    {x : ι → ℝ} (hx : x ∈ Box.Icc J) :
    IntegrationParams.Riemann.MemBaseSet I c (fun _ : ι → ℝ ↦ ⟨r, hr⟩)
      (retaggedAt π (J := J) x (Box.le_iff_Icc.1 (π.le_of_mem' J hJ) hx)) := by
  let hxI : x ∈ Box.Icc I := Box.le_iff_Icc.1 (π.le_of_mem' J hJ) hx
  refine ⟨retaggedAt_isSubordinate_const π hJ hr hr2 hπ.isSubordinate hx hxI, ?_, ?_, ?_⟩
  · intro _ K hK
    by_cases hKJ : K = J
    · subst K
      simpa [retaggedAt_tag_self π (J := J) (x := x) (hxI := hxI)] using hx
    · rw [retaggedAt_tag_of_ne π (J := J) (K := K) (x := x) (hxI := hxI) hKJ]
      exact hπ.isHenstock rfl K hK
  · intro hD
    cases hD
  · intro hD
    cases hD

/-- A common fine Riemann partition controls the single-box variation
term obtained by retagging one box. -/
private lemma single_box_variation_le_of_riemann_partition
    {f : (Fin 1 → ℝ) → ℝ} {I : Box (Fin 1)}
    (hf :
      Integrable I IntegrationParams.Riemann f volume.toBoxAdditive.toSMul)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ π : TaggedPrepartition I,
      π.IsPartition ∧
      IntegrationParams.Riemann.MemBaseSet I I.distortion
        (hf.convergenceR (ε / 2) I.distortion) π ∧
      ∀ J ∈ π, ∀ x ∈ Box.Icc J,
        ‖volume.toBoxAdditive.toSMul J (f x - f (π.tag J))‖ ≤ ε := by
  classical
  -- Choose one partition subordinate to half of the constant Riemann radius.
  let r : ℝ := hf.convergenceR (ε / 2) I.distortion 0
  have hr : 0 < r := (hf.convergenceR (ε / 2) I.distortion 0).2
  have hr2 : 0 < r / 2 := half_pos hr
  let rhalf : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ) := fun _ ↦ ⟨r / 2, hr2⟩
  obtain ⟨π, hπhalf, hπp⟩ :=
    IntegrationParams.exists_memBaseSet_isPartition IntegrationParams.Riemann I le_rfl rhalf
  have hconst :
      ∀ x : Fin 1 → ℝ,
        hf.convergenceR (ε / 2) I.distortion x = hf.convergenceR (ε / 2) I.distortion 0 := by
    intro x
    exact hf.convergenceR_cond (ε / 2) I.distortion rfl x
  have hπ :
      IntegrationParams.Riemann.MemBaseSet I I.distortion
        (hf.convergenceR (ε / 2) I.distortion) π := by
    -- The half-radius partition is automatically subordinate to the larger convergence radius.
    refine hπhalf.mono (I := I) le_rfl le_rfl ?_
    intro x hx
    rw [hconst x]
    change (r / 2 : ℝ) ≤ r
    linarith
  refine ⟨π, hπp, hπ, ?_⟩
  intro J hJ x hx
  let hxI : x ∈ Box.Icc I := Box.le_iff_Icc.1 (π.le_of_mem' J hJ) hx
  have hπret :
      IntegrationParams.Riemann.MemBaseSet I I.distortion
        (hf.convergenceR (ε / 2) I.distortion)
        (retaggedAt π (J := J) x hxI) := by
    -- Retagging one box stays within the full convergence radius.
    have hπret_half :
        IntegrationParams.Riemann.MemBaseSet I I.distortion
          (fun _ : Fin 1 → ℝ ↦ ⟨r, hr⟩)
          (retaggedAt π (J := J) x hxI) := by
      simpa [r] using
        retaggedAt_memBaseSet_riemann_of_const (π := π) (J := J) hJ hr hr2 hπhalf hx
    refine hπret_half.mono (I := I) le_rfl le_rfl ?_
    intro y hy
    rw [hconst y]
  -- Compare the original and retagged sums through the common Riemann limit.
  have hdist :
      dist (integralSum f volume.toBoxAdditive.toSMul (retaggedAt π (J := J) x hxI))
        (integralSum f volume.toBoxAdditive.toSMul π) ≤ ε := by
    have hhalf : 0 < ε / 2 := half_pos hε
    have :=
      hf.dist_integralSum_le_of_memBaseSet hhalf hhalf hπret hπ rfl
    simpa [add_halves] using this
  -- The difference of the two sums is exactly the single-box variation term.
  rw [dist_eq_norm] at hdist
  simpa [integralSum_retaggedAt_sub_eq π hJ] using hdist

/-- One-dimensional Riemann box integrability forces a uniform bound on
the lifted integrand over the closed interval box. -/
theorem boundedOn_realIntervalBox_of_riemannIntegrable
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf :
      Integrable (Box.ofRealInterval a b hab) IntegrationParams.Riemann
        (fun x ↦ f (x 0)) volume.toBoxAdditive.toSMul) :
    ∃ C : ℝ, ∀ x ∈ Box.Icc (Box.ofRealInterval a b hab), ‖f (x 0)‖ ≤ C := by
  classical
  let I := Box.ofRealInterval a b hab
  let g : (Fin 1 → ℝ) → ℝ := fun x ↦ f (x 0)
  obtain ⟨π, hπp, _, hvariation⟩ :=
    single_box_variation_le_of_riemann_partition (I := I) (f := g) hf zero_lt_one
  let boxBound : Box (Fin 1) → ℝ := fun J ↦ ‖g (π.tag J)‖ + (volume.toBoxAdditive J)⁻¹
  let C : ℝ := max ‖f a‖ (∑ J ∈ π.boxes, boxBound J)
  refine ⟨C, ?_⟩
  intro x hx
  by_cases hxa : x 0 = a
  · -- The left endpoint is the only point of `Box.Icc I` not covered by the half-open partition.
    simp [C, hxa]
  · have hxI : x ∈ I := by
      intro i
      fin_cases i
      exact ⟨lt_of_le_of_ne (hx.1 0) (Ne.symm hxa), hx.2 0⟩
    rcases hπp x hxI with ⟨J, hJ, hxJ⟩
    have hvol_nonneg : 0 ≤ volume.toBoxAdditive J := by
      simp [MeasureTheory.Measure.toBoxAdditive_apply]
    have hvol_eq : volume.toBoxAdditive J = J.upper 0 - J.lower 0 := by
      simpa using (Box.volume_apply J)
    have hvol_pos : 0 < volume.toBoxAdditive J := by
      rw [hvol_eq]
      exact sub_pos.2 (J.lower_lt_upper 0)
    have hmul : volume.toBoxAdditive J * ‖g x - g (π.tag J)‖ ≤ 1 := by
      have hvarJ := hvariation J hJ x (Box.coe_subset_Icc hxJ)
      have hvarJ' : |volume.real (J : Set (Fin 1 → ℝ))| * ‖g x - g (π.tag J)‖ ≤ 1 := by
        simpa [BoxAdditiveMap.toSMul_apply, smul_eq_mul, Real.norm_eq_abs,
          MeasureTheory.Measure.toBoxAdditive_apply] using hvarJ
      simpa [MeasureTheory.Measure.toBoxAdditive_apply, abs_of_nonneg measureReal_nonneg] using
        hvarJ'
    have hdiff : ‖g x - g (π.tag J)‖ ≤ (volume.toBoxAdditive J)⁻¹ := by
      rw [inv_eq_one_div]
      exact (le_div_iff₀ hvol_pos).2 (by simpa [mul_comm] using hmul)
    have hboxBound_nonneg : ∀ K ∈ π.boxes, 0 ≤ boxBound K := by
      intro K hK
      exact add_nonneg (norm_nonneg _) (inv_nonneg.2 (by
        simp [MeasureTheory.Measure.toBoxAdditive_apply]))
    calc
      ‖f (x 0)‖ = ‖g x‖ := rfl
      _ = ‖(g x - g (π.tag J)) + g (π.tag J)‖ := by
        congr 1
        ring
      _ ≤ ‖g x - g (π.tag J)‖ + ‖g (π.tag J)‖ := norm_add_le _ _
      _ ≤ (volume.toBoxAdditive J)⁻¹ + ‖g (π.tag J)‖ := add_le_add hdiff le_rfl
      _ = boxBound J := by rw [add_comm]
      _ ≤ ∑ K ∈ π.boxes, boxBound K := Finset.single_le_sum hboxBound_nonneg hJ
      _ ≤ C := le_max_right _ _

/-- One common fine Riemann partition controls the integral sums from two
arbitrary boxwise retaggings of that partition. -/
private lemma integralSum_twoRetaggings_le_of_riemannIntegrable
    {g : (Fin 1 → ℝ) → ℝ} {I : Box (Fin 1)}
    (hf : Integrable I IntegrationParams.Riemann g volume.toBoxAdditive.toSMul)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ π : TaggedPrepartition I,
      π.IsPartition ∧
      IntegrationParams.Riemann.MemBaseSet I I.distortion
        (hf.convergenceR (ε / 2) I.distortion) π ∧
      ∀ τ₁ τ₂ : Box (Fin 1) → Fin 1 → ℝ,
        (∀ J ∈ π, τ₁ J ∈ Box.Icc J) →
        (∀ J ∈ π, τ₂ J ∈ Box.Icc J) →
        (∀ J, τ₁ J ∈ Box.Icc I) →
        (∀ J, τ₂ J ∈ Box.Icc I) →
        ‖∑ J ∈ π.boxes, volume.toBoxAdditive.toSMul J (g (τ₁ J) - g (τ₂ J))‖ ≤ ε := by
  classical
  let r : ℝ := hf.convergenceR (ε / 2) I.distortion 0
  have hr : 0 < r := (hf.convergenceR (ε / 2) I.distortion 0).2
  have hr2 : 0 < r / 2 := half_pos hr
  let rhalf : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ) := fun _ ↦ ⟨r / 2, hr2⟩
  -- Choose one partition subordinate to the half-radius gauge.
  obtain ⟨π, hπhalf, hπp⟩ :=
    IntegrationParams.exists_memBaseSet_isPartition IntegrationParams.Riemann I le_rfl rhalf
  have hconst :
      ∀ x : Fin 1 → ℝ,
        hf.convergenceR (ε / 2) I.distortion x = hf.convergenceR (ε / 2) I.distortion 0 := by
    -- For the Riemann filter, the convergence gauge is constant in the tag.
    intro x
    exact hf.convergenceR_cond (ε / 2) I.distortion rfl x
  refine ⟨π, hπp, ?_, ?_⟩
  · -- The half-radius partition is automatically subordinate to the larger convergence radius.
    refine hπhalf.mono (I := I) le_rfl le_rfl ?_
    intro x hx
    rw [hconst x]
    change (r / 2 : ℝ) ≤ r
    linarith
  · intro τ₁ τ₂ hτ₁ hτ₂ _ _
    let complete (τ : Box (Fin 1) → Fin 1 → ℝ) (J : Box (Fin 1)) :=
      if J ∈ π then τ J else J.lower
    have hcomplete (τ : Box (Fin 1) → Fin 1 → ℝ)
        (hτ : ∀ J ∈ π, τ J ∈ Box.Icc J) (J : Box (Fin 1)) :
        complete τ J ∈ Box.Icc J := by
      by_cases hJ : J ∈ π
      · simpa [complete, hJ] using hτ J hJ
      · simp [complete, hJ]
    let π₁ := π.retag (complete τ₁) (hcomplete τ₁ hτ₁)
    let π₂ := π.retag (complete τ₂) (hcomplete τ₂ hτ₂)
    have hπ₁_const :
        IntegrationParams.Riemann.MemBaseSet I I.distortion
          (fun _ : Fin 1 → ℝ ↦ ⟨r, hr⟩) π₁ :=
      π.retag_memBaseSet_riemann hr hr2 hπhalf (complete τ₁) (hcomplete τ₁ hτ₁)
    have hπ₂_const :
        IntegrationParams.Riemann.MemBaseSet I I.distortion
          (fun _ : Fin 1 → ℝ ↦ ⟨r, hr⟩) π₂ :=
      π.retag_memBaseSet_riemann hr hr2 hπhalf (complete τ₂) (hcomplete τ₂ hτ₂)
    have hπ₁ :
        IntegrationParams.Riemann.MemBaseSet I I.distortion
          (hf.convergenceR (ε / 2) I.distortion) π₁ := by
      refine hπ₁_const.mono (I := I) le_rfl le_rfl ?_
      intro x hx
      rw [hconst x]
    have hπ₂ :
        IntegrationParams.Riemann.MemBaseSet I I.distortion
          (hf.convergenceR (ε / 2) I.distortion) π₂ := by
      refine hπ₂_const.mono (I := I) le_rfl le_rfl ?_
      intro x hx
      rw [hconst x]
    have hUnion : π₁.iUnion = π₂.iUnion := by
      -- Retagging does not change the underlying prepartition, hence the covered set is unchanged.
      change π₁.toPrepartition.iUnion = π₂.toPrepartition.iUnion
      simp [π₁, π₂]
    have hdist :
        dist (integralSum g volume.toBoxAdditive.toSMul π₁)
          (integralSum g volume.toBoxAdditive.toSMul π₂) ≤ ε := by
      have hhalf : 0 < ε / 2 := half_pos hε
      have :=
        hf.dist_integralSum_le_of_memBaseSet hhalf hhalf hπ₁ hπ₂ hUnion
      simpa [add_halves] using this
    rw [dist_eq_norm] at hdist
    have hsum :
        integralSum g volume.toBoxAdditive.toSMul π₁ -
            integralSum g volume.toBoxAdditive.toSMul π₂ =
          ∑ J ∈ π.boxes, volume.toBoxAdditive.toSMul J (g (τ₁ J) - g (τ₂ J)) := by
      -- Expand both integral sums over the same boxes and rewrite each term with `map_sub`.
      unfold integralSum
      rw [show π₁.boxes = π.boxes from congrArg Prepartition.boxes (π.retag_toPrepartition _ _),
        show π₂.boxes = π.boxes from congrArg Prepartition.boxes (π.retag_toPrepartition _ _),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro J hJ
      change volume.toBoxAdditive.toSMul J (g (π₁.tag J)) -
          volume.toBoxAdditive.toSMul J (g (π₂.tag J)) = _
      have htag (τ : Box (Fin 1) → Fin 1 → ℝ) (hτ : ∀ K ∈ π, τ K ∈ Box.Icc K) :
          (π.retag (complete τ) (hcomplete τ hτ)).tag J = τ J :=
        (π.retag_tag_of_mem (complete τ) (hcomplete τ hτ) hJ).trans (ite_eq_left hJ)
      rw [htag τ₁ hτ₁, htag τ₂ hτ₂]
      simp only [BoxAdditiveMap.toSMul_apply, smul_sub]
    rw [← hsum]
    exact hdist

/-- A point with positive oscillation inside a closed interval box forces
every `nhdsWithin` neighborhood to contain a pair of points with a comparably large value gap. -/
private lemma highOscillation_exists_pair_of_mem_nhdsWithin
    {g : (Fin 1 → ℝ) → ℝ} {I : Box (Fin 1)} {η : ℝ}
    (hη : 0 < η) {x : Fin 1 → ℝ}
    (hx : ENNReal.ofReal η ≤ oscillationWithin g (Box.Icc I) x) {s : Set (Fin 1 → ℝ)}
    (hs : s ∈ nhdsWithin x (Box.Icc I)) :
    ∃ u ∈ s, ∃ v ∈ s, η / 2 ≤ |g u - g v| := by
  by_contra hpair
  push Not at hpair
  have hsImage : g '' s ∈ (nhdsWithin x (Box.Icc I)).map g := by
    -- The chosen neighborhood contributes one admissible image set in the infimum defining
    -- `oscillationWithin`.
    rw [Filter.mem_map]
    exact Filter.mem_of_superset hs (fun y hy ↦ Set.mem_image_of_mem g hy)
  have hdiam_le : Metric.ediam (g '' s) ≤ ENNReal.ofReal (η / 2) := by
    -- If every pair in `s` has gap `< η / 2`, then the diameter of the image is at most `η / 2`.
    rw [Metric.ediam_image_le_iff]
    intro u hu v hv
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (le_of_lt <| by
      simpa [Real.dist_eq, Real.norm_eq_abs] using hpair u hu v hv)
  have hosc_le : oscillationWithin g (Box.Icc I) x ≤ ENNReal.ofReal (η / 2) :=
    (biInf_le Metric.ediam hsImage).trans hdiam_le
  have hhalf_lt : ENNReal.ofReal (η / 2) < ENNReal.ofReal η := by
    rw [ENNReal.ofReal_lt_ofReal_iff hη]
    linarith
  -- This contradicts the assumed lower bound on the oscillation at `x`.
  exact (not_lt_of_ge hx) (lt_of_le_of_lt hosc_le hhalf_lt)

/-- The union of all partition-box boundaries, together with the outer
boundary of the ambient interval box, is null for the restricted volume measure. -/
private lemma measure_partitionBoundary_eq_zero {I : Box (Fin 1)} (π : TaggedPrepartition I) :
    (volume.restrict (Box.Icc I))
      ((⋃ J ∈ π.boxes, (Box.Icc J \ Box.Ioo J)) ∪
        (Box.Icc I \ Box.Ioo I)) = 0 := by
  have hbox_zero :
      ∀ J ∈ π.boxes, (volume.restrict (Box.Icc I)) (Box.Icc J \ Box.Ioo J) = 0 := by
    intro J hJ
    have hsubset : Box.Icc J \ Box.Ioo J ⊆ Box.Icc I := by
      intro x hx
      exact Box.le_iff_Icc.1 (π.toPrepartition.le_of_mem' J hJ) hx.1
    have hdiff_ae :
        Box.Icc J \ Box.Ioo J =ᵐ[volume] Box.Ioo J \ Box.Ioo J :=
      ae_eq_set_sdiff (μ := volume) (s := Box.Icc J) (t := Box.Ioo J)
        (s' := Box.Ioo J) (t' := Box.Ioo J) (Box.Ioo_ae_eq_Icc J).symm Filter.EventuallyEq.rfl
    calc
      (volume.restrict (Box.Icc I)) (Box.Icc J \ Box.Ioo J) =
          volume (Box.Icc J \ Box.Ioo J) := Measure.restrict_eq_self volume hsubset
      _ = 0 := by
            refine (measure_congr hdiff_ae).trans ?_
            have hmeasure_empty :
                volume (Box.Ioo J \ Box.Ioo J) = volume (⊥ : Set (Fin 1 → ℝ)) := by
              congr
              ext x
              simp
            exact hmeasure_empty.trans (measure_empty : volume (⊥ : Set (Fin 1 → ℝ)) = 0)
  have hboxes_zero :
      (volume.restrict (Box.Icc I)) (⋃ J ∈ π.boxes, (Box.Icc J \ Box.Ioo J)) = 0 := by
    have hcount : ((↑π.boxes : Set (Box (Fin 1)))).Countable := Set.to_countable _
    exact (measure_biUnion_null_iff (μ := volume.restrict (Box.Icc I)) hcount).2 hbox_zero
  have hambient_zero :
      (volume.restrict (Box.Icc I)) (Box.Icc I \ Box.Ioo I) = 0 := by
    have hdiff_ae :
        Box.Icc I \ Box.Ioo I =ᵐ[volume] Box.Ioo I \ Box.Ioo I :=
      ae_eq_set_sdiff (μ := volume) (s := Box.Icc I) (t := Box.Ioo I)
        (s' := Box.Ioo I) (t' := Box.Ioo I)
        (Box.Ioo_ae_eq_Icc I).symm Filter.EventuallyEq.rfl
    calc
      (volume.restrict (Box.Icc I)) (Box.Icc I \ Box.Ioo I) =
          volume (Box.Icc I \ Box.Ioo I) :=
            Measure.restrict_eq_self volume (by intro x hx; exact hx.1)
      _ = 0 := by
            refine (measure_congr hdiff_ae).trans ?_
            have hmeasure_empty :
                volume (Box.Ioo I \ Box.Ioo I) = volume (⊥ : Set (Fin 1 → ℝ)) := by
              congr
              ext x
              simp
            exact hmeasure_empty.trans (measure_empty : volume (⊥ : Set (Fin 1 → ℝ)) = 0)
  -- The total exceptional set is the union of two null pieces.
  exact measure_union_null hboxes_zero hambient_zero

/-- The strict low-oscillation locus on a closed interval box is open. -/
private lemma isOpen_lowOscillationSet {g : (Fin 1 → ℝ) → ℝ} {I : Box (Fin 1)} {η : ℝ} :
    IsOpen {y | oscillationWithin g (Box.Icc I) y < ENNReal.ofReal η} := by
  refine EMetric.isOpen_iff.mpr ?_
  intro x hx
  have hx' : oscillationWithin g (Box.Icc I) x < ENNReal.ofReal η := by
    simpa using hx
  obtain ⟨ε, hxε, hεη⟩ := exists_between hx'
  have hsingle :
      ∀ z ∈ ({x} : Set (Fin 1 → ℝ)), oscillationWithin g (Box.Icc I) z < ε := by
    intro z hz
    simpa [Set.mem_singleton_iff.mp hz] using hxε
  have hcompact : IsCompact ({x} : Set (Fin 1 → ℝ)) := isCompact_singleton
  rcases hcompact.uniform_oscillationWithin (D := Box.Icc I) hsingle with ⟨δ, hδ, hδosc⟩
  refine ⟨ENNReal.ofReal (δ / 2), by simpa using ENNReal.ofReal_pos.2 (half_pos hδ), ?_⟩
  intro y hy
  have hy' : edist y x < ENNReal.ofReal (δ / 2) := by
    simpa using hy
  have hball :
      g '' (Metric.eball y (ENNReal.ofReal (δ / 2)) ∩ Box.Icc I) ∈
        (nhdsWithin y (Box.Icc I)).map g := by
    rw [Filter.mem_map]
    refine Filter.mem_of_superset
      (inter_mem_nhdsWithin _ (Metric.eball_mem_nhds _ (ENNReal.ofReal_pos.2 (half_pos hδ)))) ?_
    intro z hz
    exact Set.mem_image_of_mem g ⟨hz.2, hz.1⟩
  have hsubset :
      Metric.eball y (ENNReal.ofReal (δ / 2)) ∩ Box.Icc I ⊆
        Metric.eball x (ENNReal.ofReal δ) ∩ Box.Icc I := by
    intro z hz
    refine ⟨?_, hz.2⟩
    have htriangle : edist z x ≤ edist z y + edist y x := edist_triangle _ _ _
    have hsum :
        edist z y + edist y x < ENNReal.ofReal δ := by
      have hsum' := ENNReal.add_lt_add hz.1 hy'
      have hadd :
          ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr
        ring
      exact hadd ▸ hsum'
    exact lt_of_le_of_lt htriangle hsum
  have hosc_le :
      oscillationWithin g (Box.Icc I) y ≤
        Metric.ediam (g '' (Metric.eball y (ENNReal.ofReal (δ / 2)) ∩ Box.Icc I)) :=
    biInf_le Metric.ediam hball
  have hdiam_le :
      Metric.ediam (g '' (Metric.eball y (ENNReal.ofReal (δ / 2)) ∩ Box.Icc I)) ≤ ε := by
    have himage :
        g '' (Metric.eball y (ENNReal.ofReal (δ / 2)) ∩ Box.Icc I) ⊆
          g '' (Metric.eball x (ENNReal.ofReal δ) ∩ Box.Icc I) := by
      intro w hw
      rcases hw with ⟨z, hz, rfl⟩
      exact Set.mem_image_of_mem g (hsubset hz)
    exact (Metric.ediam_mono himage).trans (hδosc x (by simp))
  simpa using lt_of_le_of_lt (hosc_le.trans hdiam_le) hεη

/-- The fixed-threshold high-oscillation set on a closed interval box is
compact. -/
private lemma isCompact_highOscillationSet {g : (Fin 1 → ℝ) → ℝ} {I : Box (Fin 1)} {η : ℝ} :
    IsCompact {y | y ∈ Box.Icc I ∧ ENNReal.ofReal η ≤ oscillationWithin g (Box.Icc I) y} := by
  have hopen : IsOpen {y | oscillationWithin g (Box.Icc I) y < ENNReal.ofReal η} :=
    isOpen_lowOscillationSet (g := g) (I := I)
  have hrepr :
      {y | y ∈ Box.Icc I ∧ ENNReal.ofReal η ≤ oscillationWithin g (Box.Icc I) y} =
        Box.Icc I \ {y | oscillationWithin g (Box.Icc I) y < ENNReal.ofReal η} := by
    ext y
    simp [not_lt]
  rw [hrepr]
  exact I.isCompact_Icc.of_isClosed_subset
    (I.isCompact_Icc.isClosed.sdiff hopen) Set.sdiff_subset

/-- The interior of a one-dimensional box is an open set. -/
private lemma isOpen_boxIoo (J : Box (Fin 1)) : IsOpen (Box.Ioo J) := by
  -- `Box.Ioo J` is a finite-coordinate product of open intervals.
  change IsOpen (Set.univ.pi fun i : Fin 1 => Set.Ioo (J.lower i) (J.upper i))
  exact isOpen_set_pi (Set.toFinite (s := (Set.univ : Set (Fin 1)))) (fun _ _ => isOpen_Ioo)

/-- The subset of the closed box hull where the oscillation is at least `η`. -/
private def highOscillationSet (I : Box (Fin 1)) (g : (Fin 1 → ℝ) → ℝ) (η : ℝ) : Set (Fin 1 → ℝ) :=
  {y | y ∈ Box.Icc I ∧ ENNReal.ofReal η ≤ oscillationWithin g (Box.Icc I) y}

/-- A high-oscillation point in the interior of a box gives two points in its closed hull
whose values differ, in decreasing order, by at least `η / 2`. -/
private lemma existsOrderedPairInBox_of_mem_highOscillationSet
    {g : (Fin 1 → ℝ) → ℝ} {I J : Box (Fin 1)} {η : ℝ} (hη : 0 < η)
    {x : Fin 1 → ℝ} (hx : x ∈ highOscillationSet I g η ∩ Box.Ioo J) :
    ∃ u ∈ Box.Icc J, ∃ v ∈ Box.Icc J, η / 2 ≤ g u - g v := by
  have hnhds : Box.Ioo J ∈ nhdsWithin x (Box.Icc I) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_boxIoo J).mem_nhds hx.2)
  obtain ⟨u, hu, v, hv, huv⟩ :=
    highOscillation_exists_pair_of_mem_nhdsWithin (g := g) (I := I) hη hx.1.2 hnhds
  by_cases hvu : g v ≤ g u
  · exact ⟨u, J.Ioo_subset_Icc hu, v, J.Ioo_subset_Icc hv,
      (abs_of_nonneg (sub_nonneg.mpr hvu)) ▸ huv⟩
  · refine ⟨v, J.Ioo_subset_Icc hv, u, J.Ioo_subset_Icc hu, ?_⟩
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hvu))] at huv
    linarith

/-- A Riemann integrable function admits a partition whose boxes meeting the high-oscillation
set in their interiors cover that set up to the partition and ambient boundaries, with total
volume at most any given positive tolerance. -/
private lemma existsFilteredPartition_covering_highOscillation
    {g : (Fin 1 → ℝ) → ℝ} {I : Box (Fin 1)}
    (hg : Integrable I IntegrationParams.Riemann g volume.toBoxAdditive.toSMul)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ π : TaggedPrepartition I,
      π.IsPartition ∧
        highOscillationSet I g η ⊆
          (π.filter fun J => (highOscillationSet I g η ∩ Box.Ioo J).Nonempty).iUnion ∪
            ((⋃ J ∈ π.boxes, (Box.Icc J \ Box.Ioo J)) ∪
              (Box.Icc I \ Box.Ioo I)) ∧
        volume.real
            (π.filter fun J => (highOscillationSet I g η ∩ Box.Ioo J).Nonempty).iUnion ≤ δ := by
  classical
  obtain ⟨π, hπp, hπmem, hretag⟩ :=
    integralSum_twoRetaggings_le_of_riemannIntegrable
      (g := g) hg (mul_pos (half_pos hη) hδ)
  have hπhen : π.IsHenstock := hπmem.isHenstock rfl
  let boundary : Set (Fin 1 → ℝ) :=
    (⋃ J ∈ π.boxes, (Box.Icc J \ Box.Ioo J)) ∪ (Box.Icc I \ Box.Ioo I)
  let πBad : TaggedPrepartition I :=
    π.filter fun J => (highOscillationSet I g η ∩ Box.Ioo J).Nonempty
  have hcover :
      highOscillationSet I g η ⊆ πBad.iUnion ∪ boundary := by
    -- Every bad point is either on the isolated boundary exceptional set or lies in the interior
    -- of its unique partition box, hence in the filtered union.
    intro x hx
    by_cases hxBoundary : x ∈ boundary
    · exact Or.inr hxBoundary
    · have hxIooI : x ∈ Box.Ioo I := by
        have hxIcc : x ∈ Box.Icc I := hx.1
        by_contra hxNotIooI
        exact hxBoundary (Or.inr ⟨hxIcc, hxNotIooI⟩)
      have hxI : x ∈ I := I.Ioo_subset_coe hxIooI
      have hπp' : π.toPrepartition.IsPartition := hπp
      rcases ExistsUnique.exists (hπp'.existsUnique hxI) with ⟨J, hJπ, hxJ⟩
      have hxIooJ : x ∈ Box.Ioo J := by
        have hxIccJ : x ∈ Box.Icc J := Box.coe_subset_Icc hxJ
        by_contra hxNotIooJ
        apply hxBoundary
        left
        refine Set.mem_iUnion.2 ⟨J, Set.mem_iUnion.2 ⟨hJπ, ?_⟩⟩
        exact ⟨hxIccJ, hxNotIooJ⟩
      have hJbad : J ∈ πBad := by
        exact π.mem_filter.2 ⟨hJπ, ⟨x, ⟨hx, hxIooJ⟩⟩⟩
      exact Or.inl (πBad.subset_iUnion hJbad hxJ)
  have hwitness :
      ∀ J ∈ πBad, ∃ u v, u ∈ Box.Icc J ∧ v ∈ Box.Icc J ∧ η / 2 ≤ g u - g v := by
    -- On every filtered box, use the bad point inside that box to obtain a large oscillation pair.
    intro J hJbad
    rcases (π.mem_filter.1 hJbad).2 with ⟨x, hxBad, hxIooJ⟩
    rcases existsOrderedPairInBox_of_mem_highOscillationSet (g := g) hη ⟨hxBad, hxIooJ⟩ with
      ⟨u, hu, v, hv, hgap⟩
    exact ⟨u, v, hu, hv, hgap⟩
  choose u₀ v₀ hu₀ hv₀ hgap using hwitness
  let τHi : Box (Fin 1) → Fin 1 → ℝ := fun J ↦ if hJ : J ∈ πBad then u₀ J hJ else π.tag J
  let τLo : Box (Fin 1) → Fin 1 → ℝ := fun J ↦ if hJ : J ∈ πBad then v₀ J hJ else π.tag J
  have hτHi_box : ∀ J ∈ π, τHi J ∈ Box.Icc J := by
    -- On filtered boxes we use the selected high-value witness; elsewhere we keep the old tag.
    intro J hJπ
    by_cases hJbad : J ∈ πBad
    · simpa [τHi, hJbad] using hu₀ J hJbad
    · simpa [τHi, hJbad] using hπhen J hJπ
  have hτLo_box : ∀ J ∈ π, τLo J ∈ Box.Icc J := by
    -- The second retagging uses the selected low-value witness on filtered boxes.
    intro J hJπ
    by_cases hJbad : J ∈ πBad
    · simpa [τLo, hJbad] using hv₀ J hJbad
    · simpa [τLo, hJbad] using hπhen J hJπ
  have hgap_selected : ∀ J ∈ πBad, η / 2 ≤ g (τHi J) - g (τLo J) := by
    -- The chosen witness pair already has the correct orientation, so the filtered gap is direct.
    intro J hJbad
    simpa [τHi, τLo, hJbad] using hgap J hJbad
  let term : Box (Fin 1) → ℝ :=
    fun J ↦ volume.toBoxAdditive.toSMul J (g (τHi J) - g (τLo J))
  have hterm_nonneg : ∀ J ∈ π.boxes, 0 ≤ term J := by
    -- Every filtered box contributes a nonnegative amount, and boxes outside the filter
    -- contribute `0` because both retaggings equal the original tag there.
    intro J hJπ
    by_cases hJbad : J ∈ πBad
    · have hvol_nonneg : 0 ≤ volume.toBoxAdditive J := by
        rw [MeasureTheory.Measure.toBoxAdditive_apply]
        exact measureReal_nonneg
      have hgap_nonneg : 0 ≤ g (τHi J) - g (τLo J) := by
        exact le_trans (le_of_lt (half_pos hη)) (hgap_selected J hJbad)
      simpa [term, BoxAdditiveMap.toSMul_apply, smul_eq_mul] using
        mul_nonneg hvol_nonneg hgap_nonneg
    · simp [term, τHi, τLo, hJbad]
  have hmeasure_selected :
      volume.real πBad.iUnion = ∑ J ∈ πBad.boxes, volume.toBoxAdditive J := by
    -- The volume of the filtered union is the sum of the filtered box volumes.
    calc
      volume.real πBad.iUnion = ∑ J ∈ πBad.boxes, volume.real (J : Set (Fin 1 → ℝ)) := by
        simpa using πBad.toPrepartition.measure_iUnion_toReal (μ := volume)
      _ = ∑ J ∈ πBad.boxes, volume.toBoxAdditive J := by
        refine Finset.sum_congr rfl ?_
        intro J hJ
        simp [MeasureTheory.Measure.toBoxAdditive_apply]
  have hterm_lower :
      ∀ J ∈ πBad.boxes, (η / 2) * volume.toBoxAdditive J ≤ term J := by
    -- Each filtered box contributes at least `(η / 2) * volume(J)`.
    intro J hJ
    have hJbad : J ∈ πBad := hJ
    have hvol_nonneg : 0 ≤ volume.toBoxAdditive J := by
      rw [MeasureTheory.Measure.toBoxAdditive_apply]
      exact measureReal_nonneg
    have hmul := mul_le_mul_of_nonneg_left (hgap_selected J hJbad) hvol_nonneg
    simpa [term, BoxAdditiveMap.toSMul_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
      using hmul
  have hsum_selected_le_all :
      ∑ J ∈ πBad.boxes, term J ≤ ∑ J ∈ π.boxes, term J := by
    -- The filtered sum is a sub-sum of the full partition sum, and the omitted terms are
    -- nonnegative.
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun J hJ ↦ (π.mem_filter.1 hJ).1)
      (fun J hJπ hJnot ↦ hterm_nonneg J hJπ)
  have hsum_lower :
      (η / 2) * volume.real πBad.iUnion ≤ ∑ J ∈ π.boxes, term J := by
    -- Translate the filtered-volume objective into the retagging sum lower bound.
    calc
      (η / 2) * volume.real πBad.iUnion =
          ∑ J ∈ πBad.boxes, (η / 2) * volume.toBoxAdditive J := by
            rw [hmeasure_selected, Finset.mul_sum]
      _ ≤ ∑ J ∈ πBad.boxes, term J := Finset.sum_le_sum hterm_lower
      _ ≤ ∑ J ∈ π.boxes, term J := hsum_selected_le_all
  have hsum_bound :
      ‖∑ J ∈ π.boxes, term J‖ ≤ (η / 2) * δ := by
    -- The common fine partition controls both retaggings simultaneously.
    let complete (τ : Box (Fin 1) → Fin 1 → ℝ) (J : Box (Fin 1)) :=
      if J ∈ π then τ J else π.tag J
    have hmember (τ : Box (Fin 1) → Fin 1 → ℝ)
        (hτ : ∀ J ∈ π, τ J ∈ Box.Icc J) :
        ∀ J ∈ π, complete τ J ∈ Box.Icc J := by
      intro J hJ
      simpa [complete, hJ] using hτ J hJ
    have hambient (τ : Box (Fin 1) → Fin 1 → ℝ)
        (hτ : ∀ J ∈ π, τ J ∈ Box.Icc J) :
        ∀ J, complete τ J ∈ Box.Icc I := by
      intro J
      by_cases hJ : J ∈ π
      · exact Box.le_iff_Icc.1 (π.le_of_mem' J hJ) (hmember τ hτ J hJ)
      · simpa [complete, hJ] using π.tag_mem_Icc J
    have hsum :
        (∑ J ∈ π.boxes, volume.toBoxAdditive.toSMul J
          (g (complete τHi J) - g (complete τLo J))) = ∑ J ∈ π.boxes, term J := by
      refine Finset.sum_congr rfl ?_
      intro J hJ
      simp only [term, complete, ite_eq_left (show J ∈ π from hJ)]
    rw [← hsum]
    exact hretag _ _ (hmember τHi hτHi_box) (hmember τLo hτLo_box)
      (hambient τHi hτHi_box) (hambient τLo hτLo_box)
  have hsum_nonneg : 0 ≤ ∑ J ∈ π.boxes, term J := Finset.sum_nonneg hterm_nonneg
  rw [Real.norm_of_nonneg hsum_nonneg] at hsum_bound
  have hvolume_le : volume.real πBad.iUnion ≤ δ := by
    have hscaled : (η / 2) * volume.real πBad.iUnion ≤ (η / 2) * δ :=
      le_trans hsum_lower hsum_bound
    have hvol_nonneg : 0 ≤ volume.real πBad.iUnion := measureReal_nonneg
    nlinarith
  exact ⟨π, hπp, by simpa [πBad, boundary] using hcover, by simpa [πBad] using hvolume_le⟩

/-- Every fixed positive high-oscillation set on the closed interval box
has zero restricted volume measure. -/
private lemma measure_highOscillationSet_eq_zero_of_riemannIntegrable
    {g : (Fin 1 → ℝ) → ℝ} {I : Box (Fin 1)}
    (hf : Integrable I IntegrationParams.Riemann g volume.toBoxAdditive.toSMul)
    {η : ℝ} (hη : 0 < η) :
    (volume.restrict (Box.Icc I))
      {y | y ∈ Box.Icc I ∧ ENNReal.ofReal η ≤ oscillationWithin g (Box.Icc I) y} = 0 := by
  classical
  let μ : Measure (Fin 1 → ℝ) := volume.restrict (Box.Icc I)
  let K := highOscillationSet I g η
  change μ K = 0
  by_contra hK
  have hμ_univ : μ Set.univ < ⊤ := by
    rw [show μ = volume.restrict (Box.Icc I) from rfl, Measure.restrict_apply_univ]
    exact I.isCompact_Icc.measure_lt_top
  have hμ_lt_top (s : Set (Fin 1 → ℝ)) : μ s < ⊤ :=
    (measure_mono (Set.subset_univ s)).trans_lt hμ_univ
  have hKcompact : IsCompact K := isCompact_highOscillationSet (g := g) (I := I)
  have hKpos : 0 < μ.real K := ENNReal.toReal_pos hK (hKcompact.measure_lt_top (μ := μ)).ne
  obtain ⟨δ, hδ, hδlt⟩ := exists_between hKpos
  obtain ⟨π, _, hcover, hvol⟩ := existsFilteredPartition_covering_highOscillation hf hη hδ
  let S := (π.filter fun J => (K ∩ Box.Ioo J).Nonempty).iUnion
  let boundary :=
    (⋃ J ∈ π.boxes, (Box.Icc J \ Box.Ioo J)) ∪ (Box.Icc I \ Box.Ioo I)
  have hnull : μ boundary = 0 := measure_partitionBoundary_eq_zero π
  have hsub : S ⊆ Box.Icc I := fun _ hx ↦ Box.coe_subset_Icc
    ((π.filter fun J => (K ∩ Box.Ioo J).Nonempty).iUnion_subset hx)
  have hKsub : K \ boundary ⊆ S := by
    intro x hx
    exact (hcover hx.1).resolve_right hx.2
  have hle : μ.real K ≤ μ.real S := by
    have hdiff : μ (K \ boundary) = μ K := measure_sdiff_null hnull
    exact ENNReal.toReal_mono (hμ_lt_top S).ne (hdiff ▸ measure_mono hKsub)
  have hrestrict : μ.real S = volume.real S := by
    simp only [measureReal_def, μ, Measure.restrict_eq_self volume hsub]
  exact (not_lt_of_ge (hle.trans (hrestrict.trans_le hvol))) hδlt

/-- One-dimensional Riemann box integrability implies continuity within the closed hull
almost everywhere for volume restricted to that hull. -/
theorem aeContinuousWithinAt_realIntervalBox_of_riemannIntegrable
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf :
      Integrable (Box.ofRealInterval a b hab) IntegrationParams.Riemann
        (fun x ↦ f (x 0)) volume.toBoxAdditive.toSMul) :
    ∀ᵐ x ∂(volume.restrict (Box.Icc (Box.ofRealInterval a b hab))),
      ContinuousWithinAt (fun x : Fin 1 → ℝ ↦ f (x 0))
        (Box.Icc (Box.ofRealInterval a b hab)) x := by
  let I := Box.ofRealInterval a b hab
  let g : (Fin 1 → ℝ) → ℝ := fun x ↦ f (x 0)
  let μI : Measure (Fin 1 → ℝ) := volume.restrict (Box.Icc I)
  obtain ⟨C, hC⟩ := boundedOn_realIntervalBox_of_riemannIntegrable hab hf
  have hImageBounded : Bornology.IsBounded (g '' Box.Icc I) := by
    -- The uniform norm bound on the closed box controls the whole image.
    refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).2 ?_
    refine ⟨max C 0, ?_⟩
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hnorm : ‖g x‖ ≤ max C 0 := le_trans (hC x hx) (le_max_left _ _)
    simpa [Metric.mem_closedBall] using hnorm
  have hosc_ne_top : ∀ x ∈ Box.Icc I, oscillationWithin g (Box.Icc I) x ≠ ⊤ := by
    -- The oscillation is bounded above by the diameter of the bounded image of the whole box.
    intro x hx
    have hsImage : g '' Box.Icc I ∈ (nhdsWithin x (Box.Icc I)).map g := by
      rw [Filter.mem_map]
      exact Filter.mem_of_superset self_mem_nhdsWithin (fun y hy ↦ Set.mem_image_of_mem g hy)
    have hosc_le : oscillationWithin g (Box.Icc I) x ≤ Metric.ediam (g '' Box.Icc I) :=
      biInf_le Metric.ediam hsImage
    exact ne_of_lt (lt_of_le_of_lt hosc_le hImageBounded.ediam_ne_top.lt_top)
  let bad : ℕ → Set (Fin 1 → ℝ) :=
    fun n ↦ {x | x ∈ Box.Icc I ∧
      ENNReal.ofReal (1 / (n + 1 : ℝ)) ≤ oscillationWithin g (Box.Icc I) x}
  have hbad_threshold_zero : ∀ n, μI (bad n) = 0 := by
    -- Each fixed threshold is null by the retagging contradiction above.
    intro n
    have hηn : 0 < (1 / (n + 1 : ℝ)) := by positivity
    simpa [μI, bad] using
      measure_highOscillationSet_eq_zero_of_riemannIntegrable (I := I) (g := g) hf hηn
  have hbadUnion_zero : μI (⋃ n, bad n) = 0 := by
    exact measure_iUnion_null (μ := μI) (s := bad) hbad_threshold_zero
  have hbadUnion_ae : ∀ᵐ x ∂μI, x ∉ ⋃ n, bad n := by
    rw [ae_iff]
    have hset : {a | ¬a ∉ ⋃ n, bad n} = ⋃ n, bad n := by
      ext x
      simp
    rw [hset]
    exact hbadUnion_zero
  -- Outside the countable union of null threshold sets, the oscillation must be zero.
  filter_upwards [self_mem_ae_restrict I.measurableSet_Icc, hbadUnion_ae] with x hxI hxBad
  have hosc_zero : oscillationWithin g (Box.Icc I) x = 0 := by
    by_contra hosc
    have hosc_pos : oscillationWithin g (Box.Icc I) x ≠ 0 := hosc
    have hosc_pos_real : 0 < (oscillationWithin g (Box.Icc I) x).toReal :=
      ENNReal.toReal_pos hosc_pos (hosc_ne_top x hxI)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hosc_pos_real
    have hthreshold :
        ENNReal.ofReal (1 / (n + 1 : ℝ)) ≤ oscillationWithin g (Box.Icc I) x := by
      rw [ENNReal.ofReal_le_iff_le_toReal (hosc_ne_top x hxI)]
      exact le_of_lt hn
    have hxBad' : x ∈ ⋃ n, bad n := by
      refine Set.mem_iUnion.2 ⟨n, ?_⟩
      exact ⟨hxI, hthreshold⟩
    exact hxBad hxBad'
  exact (OscillationWithin.eq_zero_iff_continuousWithinAt g hxI).1 hosc_zero

/-- A function with bounded image on a closed interval has a uniform norm bound there. -/
private lemma exists_norm_bound_on_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hb : Bornology.IsBounded (f '' Set.Icc a b)) :
    ∃ C : ℝ, ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  exact ⟨C, fun x hx ↦ hC (f x) (Set.mem_image_of_mem f hx)⟩

/-- A uniform norm bound on a real interval bounds the coordinate lift on the closed box hull. -/
private lemma liftedNormBoundOnRealIntervalBox {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hb : ∃ C : ℝ, ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ C) :
    ∃ C : ℝ, ∀ y ∈ Box.Icc (Box.ofRealInterval a b hab), ‖f (y 0)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, fun y hy ↦ hC (y 0) ?_⟩
  rw [Box.Icc_ofRealInterval] at hy
  simpa [Set.mem_Icc, Pi.le_def] using hy

/-- Evaluating the unique coordinate sends the closed hull of the interval box onto `[a, b]`. -/
private lemma funUnique_image_realIntervalBox {a b : ℝ} (hab : a < b) :
    (MeasurableEquiv.funUnique (Fin 1) ℝ) '' Box.Icc (Box.ofRealInterval a b hab) =
      Set.Icc a b := by
  rw [Box.Icc_ofRealInterval]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [Set.mem_Icc, Pi.le_def] using hy
  · intro hx
    refine ⟨fun _ ↦ x, ?_, rfl⟩
    simpa [Set.mem_Icc, Pi.le_def] using hx

/-- Continuity of the coordinate lift within the closed box hull is equivalent to continuity
of the original function within the real interval at the corresponding coordinate. -/
private lemma continuousWithinAt_funUnique_iff {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {y : Fin 1 → ℝ} (hy : y ∈ Box.Icc (Box.ofRealInterval a b hab)) :
    ContinuousWithinAt (fun z : Fin 1 → ℝ ↦ f (z 0)) (Box.Icc (Box.ofRealInterval a b hab)) y ↔
      ContinuousWithinAt f (Set.Icc a b) (y 0) := by
  let e := Homeomorph.funUnique (Fin 1) ℝ
  have hmem (z : Fin 1 → ℝ) :
      z ∈ Box.Icc (Box.ofRealInterval a b hab) ↔ e z ∈ Set.Icc a b := by
    constructor
    · intro hz
      exact (funUnique_image_realIntervalBox hab) ▸ Set.mem_image_of_mem _ hz
    · intro hz
      rw [← funUnique_image_realIntervalBox hab] at hz
      obtain ⟨w, hw, hew⟩ := hz
      rwa [show w = z from e.injective hew] at hw
  let eSub : Box.Icc (Box.ofRealInterval a b hab) ≃ₜ Set.Icc a b := e.subtype hmem
  have hy' : y 0 ∈ Set.Icc a b := (hmem y).mp hy
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hy,
    continuousWithinAt_iff_continuousAt_domRestrict _ hy']
  exact eSub.comp_continuousAt_iff' ((Set.Icc a b).domRestrict f) ⟨y, hy⟩

/-- Almost-everywhere continuity within the closed interval and within its lifted box hull
agree for the respective restrictions of Lebesgue volume. -/
private lemma aeContinuousWithinAt_funUnique_iff {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    (∀ᵐ y ∂(volume.restrict (Box.Icc (Box.ofRealInterval a b hab))),
      ContinuousWithinAt (fun z : Fin 1 → ℝ ↦ f (z 0)) (Box.Icc (Box.ofRealInterval a b hab)) y) ↔
      ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ContinuousWithinAt f (Set.Icc a b) x := by
  let I := Box.ofRealInterval a b hab
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hpreimage : e ⁻¹' Set.Icc a b = Box.Icc I := by
    rw [← funUnique_image_realIntervalBox hab]
    exact Set.preimage_image_eq _ e.injective
  have hmap : Measure.map e (volume.restrict (Box.Icc I)) = volume.restrict (Set.Icc a b) := by
    have hevolume : Measure.map e volume = volume :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).map_eq
    rw [← hpreimage, ← e.restrict_map, hevolume]
  rw [← hmap, e.measurableEmbedding.ae_map_iff]
  have hmem := self_mem_ae_restrict (μ := volume) I.measurableSet_Icc
  constructor
  · intro hc
    filter_upwards [hmem, hc] with y hy hyc
    exact (continuousWithinAt_funUnique_iff hab hy).mp hyc
  · intro hc
    filter_upwards [hmem, hc] with y hy hyc
    exact (continuousWithinAt_funUnique_iff hab hy).mpr hyc

/-- A real-valued function with bounded image on a nondegenerate closed interval is
Riemann integrable there, in the one-dimensional volume-weighted box model, if and only if
it is continuous within the interval almost everywhere for restricted Lebesgue volume. -/
theorem riemannIntegrableOn_realInterval_iff_aeContinuousWithinAt
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hb : Bornology.IsBounded (f '' Set.Icc a b)) :
    Integrable (Box.ofRealInterval a b hab) IntegrationParams.Riemann
        (fun x ↦ f (x 0)) volume.toBoxAdditive.toSMul ↔
      ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ContinuousWithinAt f (Set.Icc a b) x := by
  rw [← aeContinuousWithinAt_funUnique_iff hab]
  exact ⟨aeContinuousWithinAt_realIntervalBox_of_riemannIntegrable hab,
    integrable_of_bounded_and_ae_continuousWithinAt IntegrationParams.Riemann
      (liftedNormBoundOnRealIntervalBox hab (exists_norm_bound_on_Icc hb)) volume⟩

/-- For a function with bounded image on `[0,1]`, Riemann integrability in the one-dimensional
box model is equivalent to continuity within `[0,1]` almost everywhere for Lebesgue volume
restricted to that interval. -/
theorem riemannIntegrableOn_unitInterval_iff_aeContinuousWithinAt
    {f : ℝ → ℝ} (hb : Bornology.IsBounded (f '' Set.Icc (0 : ℝ) 1)) :
    RiemannIntegrableOnUnitInterval f ↔
      ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ContinuousWithinAt f (Set.Icc (0 : ℝ) 1) x :=
  riemannIntegrableOn_realInterval_iff_aeContinuousWithinAt zero_lt_one hb

/-- Riemann box integrability of the unique-coordinate lift implies Lebesgue interval
integrability and gives the Lebesgue interval integral as the Riemann box integral. -/
private lemma riemann_box_intervalIntegrable_and_hasIntegral
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf :
      Integrable (Box.ofRealInterval a b hab) IntegrationParams.Riemann
        (fun x ↦ f (x 0)) volume.toBoxAdditive.toSMul) :
    IntervalIntegrable f volume a b ∧
      HasIntegral (Box.ofRealInterval a b hab) IntegrationParams.Riemann
        (fun x ↦ f (x 0)) volume.toBoxAdditive.toSMul (∫ x in a..b, f x ∂volume) := by
  let I := Box.ofRealInterval a b hab
  let g : (Fin 1 → ℝ) → ℝ := fun x ↦ f (x 0)
  have h_bound :
      ∃ C : ℝ, ∀ x ∈ Box.Icc I, ‖g x‖ ≤ C := by
    -- Repackage the existing box bound using the local names `I` and `g`.
    simpa [I, g] using boundedOn_realIntervalBox_of_riemannIntegrable hab hf
  have h_ae_raw :
      ∀ᵐ x ∂(volume.restrict (Box.Icc I)), ContinuousWithinAt g (Box.Icc I) x := by
    simpa [I, g] using aeContinuousWithinAt_realIntervalBox_of_riemannIntegrable hab hf
  have h_integrableOn_Icc : IntegrableOn g (Box.Icc I) volume := by
    -- Build Bochner integrability on the closed box from a measurable full-measure continuity set
    -- and the uniform box bound.
    let bad : Set (Fin 1 → ℝ) := {x | ¬ ContinuousWithinAt g (Box.Icc I) x}
    have hbad_zero : volume.restrict (Box.Icc I) bad = 0 := by
      simpa [bad] using (ae_iff.1 h_ae_raw)
    obtain ⟨U, hbadU, hU_meas, hU_zero⟩ := exists_measurable_superset_of_null hbad_zero
    let good : Set (Fin 1 → ℝ) := Box.Icc I \ U
    have hgood_meas : MeasurableSet good := by
      simp [good, hU_meas, I.measurableSet_Icc]
    have hgood_cont : ContinuousOn g good := by
      -- On the measurable full-measure subset `good`, continuity within `Box.Icc I` restricts to
      -- continuity within `good`.
      intro x hx
      have hxcont : ContinuousWithinAt g (Box.Icc I) x := by
        by_contra hxnot
        exact hx.2 (hbadU hxnot)
      exact hxcont.mono <| by
        intro y hy
        exact hy.1
    have hgood_ae : good =ᵐ[volume.restrict (Box.Icc I)] Box.Icc I := by
      have hU_ae : ∀ᵐ x ∂(volume.restrict (Box.Icc I)), x ∉ U := by
        rw [ae_iff]
        simpa using hU_zero
      filter_upwards [self_mem_ae_restrict I.measurableSet_Icc, hU_ae] with x hxI hxU
      apply propext
      constructor
      · intro hx
        exact hx.1
      · intro _
        exact ⟨hxI, hxU⟩
    have h_aestronglyMeasurable : AEStronglyMeasurable g (volume.restrict (Box.Icc I)) := by
      have hrestrict :
          (volume.restrict (Box.Icc I)).restrict good =
            (volume.restrict (Box.Icc I)).restrict (Box.Icc I) :=
        Measure.restrict_congr_set hgood_ae
      have hgood_aemeasurable :
          AEMeasurable g ((volume.restrict (Box.Icc I)).restrict good) :=
        hgood_cont.aemeasurable (μ := volume.restrict (Box.Icc I)) hgood_meas
      rw [hrestrict] at hgood_aemeasurable
      have hgood_aemeasurable' : AEMeasurable g (volume.restrict (Box.Icc I)) := by
        simpa [Measure.restrict_restrict, I.measurableSet_Icc] using hgood_aemeasurable
      exact hgood_aemeasurable'.aestronglyMeasurable
    have h_hasFiniteIntegral : HasFiniteIntegral g (volume.restrict (Box.Icc I)) := by
      have hfinite : IsFiniteMeasure (volume.restrict (Box.Icc I)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact I.isCompact_Icc.measure_lt_top⟩
      obtain ⟨C, hC⟩ := h_bound
      refine @HasFiniteIntegral.of_bounded _ _ _ _ _ hfinite _ C ?_
      filter_upwards [self_mem_ae_restrict I.measurableSet_Icc] with x hx
      exact hC x hx
    exact ⟨h_aestronglyMeasurable, h_hasFiniteIntegral⟩
  have h_I_ae_Icc : (I : Set (Fin 1 → ℝ)) =ᵐ[volume] Box.Icc I := I.coe_ae_eq_Icc
  have h_integrableOn_I : IntegrableOn g I volume :=
    h_integrableOn_Icc.congr_set_ae h_I_ae_Icc
  have h_integrableOn_realIoc : IntegrableOn f (Set.Ioc a b) volume := by
    -- Transport the half-open box integrability back to the real interval.
    have h_integrableOn_pi : IntegrableOn g (Set.Ioc ![a] ![b]) volume := by
      simpa [I, g, Box.coe_ofRealInterval] using h_integrableOn_I
    simpa [g] using
      (integrableOn_Ioc_funUnique_iff (f := f) (a := a) (b := b)).1 h_integrableOn_pi
  have h_interval : IntervalIntegrable f volume a b := by
    -- Interval integrability is exactly integrability on `(a, b]` for `a ≤ b`.
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact h_integrableOn_realIoc
  have h_henstock_set :
      HasIntegral I IntegrationParams.Henstock g volume.toBoxAdditive.toSMul
        (∫ x in I, g x ∂volume) :=
    IntegrableOn.hasBoxIntegral h_integrableOn_I IntegrationParams.Henstock rfl
  have h_henstock_riemannValue :
      HasIntegral I IntegrationParams.Henstock g volume.toBoxAdditive.toSMul
        (integral I IntegrationParams.Riemann g volume.toBoxAdditive.toSMul) :=
    (hf.hasIntegral).mono BoxIntegral.IntegrationParams.henstock_le_riemann
  have h_value_eq :
      integral I IntegrationParams.Riemann g volume.toBoxAdditive.toSMul =
        ∫ x in a..b, f x ∂volume := by
    -- Uniqueness for the Henstock integral identifies the Riemann box integral with the set
    -- integral on the half-open box, then the `Fin 1` model collapses to the real interval.
    calc
      integral I IntegrationParams.Riemann g volume.toBoxAdditive.toSMul =
          ∫ x in I, g x ∂volume :=
        HasIntegral.unique h_henstock_riemannValue h_henstock_set
      _ = ∫ x in Set.Ioc a b, f x ∂volume := by
        simpa [I, g, Box.coe_ofRealInterval] using
          (setIntegral_Ioc_funUnique_eq (f := f) (a := a) (b := b))
      _ = ∫ x in a..b, f x ∂volume := (intervalIntegral.integral_of_le hab.le).symm
  refine ⟨h_interval, ?_⟩
  -- Rewrite the value supplied by `hf.hasIntegral` using the Henstock/Lebesgue comparison above.
  simpa [I, g, h_value_eq] using hf.hasIntegral

-- Proof sketch: transport the Riemann-style `BoxIntegral.Integrable` hypothesis on the
-- one-dimensional box to a Lebesgue `IntervalIntegrable` statement on `a..b`, then identify the
-- resulting box integral with the interval integral.
/-- If `f` is Riemann integrable on `[a,b]`, encoded here as Riemann box
integrability of `fun x ↦ f (x 0)` on the one-dimensional box attached to `(a,b]`, then `f` is
Lebesgue integrable on `a..b`, and the interval integral equals the Riemann integral. -/
theorem intervalIntegrable_and_intervalIntegral_eq_of_riemannIntegrable
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf :
      Integrable (Box.ofRealInterval a b hab) IntegrationParams.Riemann
        (fun x ↦ f (x 0)) volume.toBoxAdditive.toSMul) :
    IntervalIntegrable f volume a b ∧
      ∫ x in a..b, f x ∂volume =
        integral (Box.ofRealInterval a b hab) IntegrationParams.Riemann
          (fun x ↦ f (x 0)) volume.toBoxAdditive.toSMul := by
  rcases riemann_box_intervalIntegrable_and_hasIntegral hab hf with ⟨hf_interval, hf_hasIntegral⟩
  refine ⟨hf_interval, ?_⟩
  -- Once the helper supplies the matching box integral, the numerical identity is immediate.
  exact hf_hasIntegral.integral_eq.symm

/-- If `f` is Riemann integrable on `[0, 1]` and strictly positive at every point of
`[0, 1]`, then its one-dimensional Riemann box integral against volume is strictly positive. -/
theorem riemannIntegral_unitInterval_pos
    {f : ℝ → ℝ}
    (hf : RiemannIntegrableOnUnitInterval f)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x) :
    0 <
      integral (Box.ofRealInterval 0 1 zero_lt_one) IntegrationParams.Riemann
        (fun x ↦ f (x 0)) volume.toBoxAdditive.toSMul := by
  rcases intervalIntegrable_and_intervalIntegral_eq_of_riemannIntegrable zero_lt_one hf with
    ⟨hf_interval, h_integral_eq⟩
  have h_interval_pos : 0 < ∫ x in (0 : ℝ)..1, f x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hf_interval
      (fun x hx ↦ hpos x <| Set.mem_Icc.mpr ⟨hx.1.le, hx.2.le⟩) zero_lt_one
  simpa only [h_integral_eq] using h_interval_pos

/-- Riemann integrability on a one-dimensional box gives Lebesgue integrability on the
closed real interval `[a, b]` and equality of its set integral with the Riemann box integral. -/
theorem integrableOn_Icc_and_integral_eq_of_riemannIntegrable
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf :
      Integrable (Box.ofRealInterval a b hab) IntegrationParams.Riemann
        (fun x ↦ f (x 0)) volume.toBoxAdditive.toSMul) :
    IntegrableOn f (Set.Icc a b) volume ∧
      ∫ x in Set.Icc a b, f x ∂volume =
        integral (Box.ofRealInterval a b hab) IntegrationParams.Riemann
          (fun x ↦ f (x 0)) volume.toBoxAdditive.toSMul := by
  rcases intervalIntegrable_and_intervalIntegral_eq_of_riemannIntegrable hab hf with
    ⟨hf_interval, h_integral_eq⟩
  have hf_Icc : IntegrableOn f (Set.Icc a b) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact hf_interval
  refine ⟨hf_Icc, ?_⟩
  calc
    ∫ x in Set.Icc a b, f x ∂volume =
        ∫ x in Set.Ioc a b, f x ∂volume := integral_Icc_eq_integral_Ioc
    _ = ∫ x in a..b, f x ∂volume := (integral_of_le hab.le).symm
    _ = integral (Box.ofRealInterval a b hab) IntegrationParams.Riemann
          (fun x ↦ f (x 0)) volume.toBoxAdditive.toSMul := h_integral_eq

end BoxIntegral
