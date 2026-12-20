/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.CurvatureBlock
import ReasLib.Geometry.DifferentialGeometry.Topology.FiberBundle.Separation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
import ReasLib.Geometry.DifferentialGeometry.Tensor.Alternating.Bundle.Defs
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.VectorBundle.Constructions

/-! # The Harnack test bundle and compact unit levels -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow


open Bundle
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

private theorem exists_isCompact_superset_quadratic_level_local
    {ZModel : Type*} [NormedAddCommGroup ZModel] [NormedSpace Real ZModel]
    [FiniteDimensional Real ZModel] [Nontrivial ZModel]
    {Z : M → Type*} [∀ x, AddCommGroup (Z x)] [∀ x, Module Real (Z x)]
    [∀ x, TopologicalSpace (Z x)]
    [TopologicalSpace (Bundle.TotalSpace ZModel Z)]
    [FiberBundle ZModel Z]
    [T2Space M]
    (q : Bundle.TotalSpace ZModel Z → Real)
    (hqcont : Continuous q)
    (hqpos : ∀ p : Bundle.TotalSpace ZModel Z, p.2 ≠ 0 → 0 < q p)
    (hqsmul : ∀ (x : M) (c : Real) (z : Z x),
      q (Bundle.TotalSpace.mk' ZModel x (c • z)) =
        c ^ 2 * q (Bundle.TotalSpace.mk' ZModel x z))
    {C : Set M} (hC : IsCompact C)
    (e : Bundle.Trivialization ZModel
      (Bundle.TotalSpace.proj (F := ZModel) (E := Z)))
    [e.IsLinear Real]
    (hCe : C ⊆ e.baseSet) :
    ∃ L : Set (Bundle.TotalSpace ZModel Z),
      IsCompact L ∧ {p | p.proj ∈ C ∧ q p = 1} ⊆ L := by
  rcases C.eq_empty_or_nonempty with hCempty | hCne
  · subst C
    refine ⟨∅, isCompact_empty, ?_⟩
    simp
  let mkSymm : M × ZModel → Bundle.TotalSpace ZModel Z := fun z =>
    Bundle.TotalSpace.mk' ZModel z.1 (e.symmL Real z.1 z.2)
  let qCoord : M × ZModel → Real := fun z => q (mkSymm z)
  have hmkSymm : ContinuousOn mkSymm (e.baseSet ×ˢ Set.univ) := by
    refine e.continuousOn_symm.congr ?_
    intro z hz
    change (Bundle.TotalSpace.mk' ZModel z.1 (e.symmL Real z.1 z.2) :
        Bundle.TotalSpace ZModel Z) =
      Bundle.TotalSpace.mk' ZModel z.1 (e.symm z.1 z.2)
    refine Bundle.TotalSpace.ext rfl ?_
    exact heq_of_eq (e.symmL_apply hz.1 z.2)
  have hqCoord : ContinuousOn qCoord (e.baseSet ×ˢ Set.univ) :=
    hqcont.comp_continuousOn hmkSymm
  let sphere : Set ZModel := Metric.sphere (0 : ZModel) 1
  let unitDomain : Set (M × ZModel) := C ×ˢ sphere
  have hSphereCompact : IsCompact sphere := isCompact_sphere 0 1
  have hSphereNonempty : sphere.Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hUnitCompact : IsCompact unitDomain := hC.prod hSphereCompact
  have hUnitNonempty : unitDomain.Nonempty := hCne.prod hSphereNonempty
  have hUnitSub : unitDomain ⊆ e.baseSet ×ˢ Set.univ :=
    Set.prod_mono hCe (Set.subset_univ sphere)
  obtain ⟨z₀, hz₀, hz₀min⟩ :=
    hUnitCompact.exists_isMinOn hUnitNonempty (hqCoord.mono hUnitSub)
  let m : Real := qCoord z₀
  have hz₀norm : ‖z₀.2‖ = 1 := by
    simpa [unitDomain, sphere, Metric.mem_sphere] using hz₀.2
  have hz₀ne : z₀.2 ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hz₀norm
    norm_num at hz₀norm
  have hsymmNe : e.symmL Real z₀.1 z₀.2 ≠ 0 := by
    intro hzero
    apply hz₀ne
    calc
      z₀.2 = e.continuousLinearMapAt Real z₀.1
          (e.symmL Real z₀.1 z₀.2) :=
        (e.continuousLinearMapAt_symmL (hCe hz₀.1) z₀.2).symm
      _ = 0 := by rw [hzero, map_zero]
  have hm : 0 < m := by
    change 0 < qCoord z₀
    exact hqpos (mkSymm z₀) hsymmNe
  let R : Real := max 1 m⁻¹
  have hbound : ∀ y v, y ∈ C → qCoord (y, v) = 1 → ‖v‖ ≤ R := by
    intro y v hy hlevel
    have hv : v ≠ 0 := by
      intro hv
      subst v
      have hqzero : qCoord (y, 0) = 0 := by
        change q (Bundle.TotalSpace.mk' ZModel y
          (e.symmL Real y (0 : ZModel))) = 0
        rw [map_zero]
        have h := hqsmul y 0 (0 : Z y)
        simpa using h
      rw [hqzero] at hlevel
      norm_num at hlevel
    have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u : ZModel := ‖v‖⁻¹ • v
    have hunorm : ‖u‖ = 1 := by
      simp [u, norm_smul, hvnorm]
    have huSphere : u ∈ sphere := by
      simpa [sphere, Metric.mem_sphere] using hunorm
    have hyu : (y, u) ∈ unitDomain := ⟨hy, huSphere⟩
    have hscale : qCoord (y, u) = ‖v‖⁻¹ ^ 2 * qCoord (y, v) := by
      change q (Bundle.TotalSpace.mk' ZModel y (e.symmL Real y u)) = _
      rw [show e.symmL Real y u = ‖v‖⁻¹ • e.symmL Real y v by
        simp [u], hqsmul]
    have hmin : m ≤ ‖v‖⁻¹ ^ 2 := by
      have h := hz₀min hyu
      change m ≤ qCoord (y, u) at h
      rw [hscale, hlevel, mul_one] at h
      exact h
    have hmul : ‖v‖ ^ 2 * m ≤ ‖v‖ ^ 2 * ‖v‖⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖v‖)
    have hcancel : ‖v‖ ^ 2 * ‖v‖⁻¹ ^ 2 = 1 := by
      field_simp
    have hnormSqMul : ‖v‖ ^ 2 * m ≤ 1 := hmul.trans_eq hcancel
    have hnormSq : ‖v‖ ^ 2 ≤ m⁻¹ := by
      rw [inv_eq_one_div]
      exact (le_div_iff₀ hm).2 (by simpa [mul_comm] using hnormSqMul)
    by_cases hvone : ‖v‖ ≤ 1
    · exact hvone.trans (le_max_left 1 m⁻¹)
    · calc
        ‖v‖ ≤ ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
        _ ≤ m⁻¹ := hnormSq
        _ ≤ R := le_max_right 1 m⁻¹
  let ambient : Set (M × ZModel) := C ×ˢ Metric.closedBall 0 R
  have hAmbientCompact : IsCompact ambient :=
    hC.prod (isCompact_closedBall 0 R)
  have hAmbientSub : ambient ⊆ e.baseSet ×ˢ Set.univ :=
    Set.prod_mono hCe (Set.subset_univ _)
  let T : Set (M × ZModel) := {z ∈ ambient | qCoord z = 1}
  have hTClosed : IsClosed T :=
    hAmbientCompact.isClosed.isClosed_eq
      (hqCoord.mono hAmbientSub) continuousOn_const
  have hTCompact : IsCompact T :=
    hAmbientCompact.of_isClosed_subset hTClosed fun _ hz => hz.1
  let L : Set (Bundle.TotalSpace ZModel Z) := mkSymm '' T
  have hTSub : T ⊆ e.baseSet ×ˢ Set.univ := fun _ hz =>
    hAmbientSub hz.1
  have hLCompact : IsCompact L :=
    hTCompact.image_of_continuousOn (hmkSymm.mono hTSub)
  refine ⟨L, hLCompact, ?_⟩
  intro p hp
  have hpbase : p.proj ∈ e.baseSet := hCe hp.1
  let z : M × ZModel := (p.proj, (e p).2)
  have hmkz : mkSymm z = p := by
    change (Bundle.TotalSpace.mk' ZModel p.proj
        (e.symmL Real p.proj (e p).2) : Bundle.TotalSpace ZModel Z) = p
    refine Bundle.TotalSpace.ext rfl ?_
    exact heq_of_eq (by
      rw [e.symmL_apply hpbase, e.symm_proj_apply p hpbase])
  have hqz : qCoord z = 1 := by
    change q (mkSymm z) = 1
    rw [hmkz]
    exact hp.2
  have hzT : z ∈ T := by
    refine ⟨⟨hp.1, ?_⟩, hqz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbound p.proj (e p).2 hp.1 hqz
  exact ⟨z, hzT, hmkz⟩

private theorem quadratic_level_isCompact
    {ZModel : Type*} [NormedAddCommGroup ZModel] [NormedSpace Real ZModel]
    [FiniteDimensional Real ZModel] [Nontrivial ZModel]
    {Z : M → Type*} [∀ x, AddCommGroup (Z x)] [∀ x, Module Real (Z x)]
    [∀ x, TopologicalSpace (Z x)]
    [TopologicalSpace (Bundle.TotalSpace ZModel Z)]
    [FiberBundle ZModel Z] [VectorBundle Real ZModel Z]
    [T2Space M] [LocallyCompactSpace M]
    (q : Bundle.TotalSpace ZModel Z → Real)
    (hqcont : Continuous q)
    (hqpos : ∀ p : Bundle.TotalSpace ZModel Z, p.2 ≠ 0 → 0 < q p)
    (hqsmul : ∀ (x : M) (c : Real) (z : Z x),
      q (Bundle.TotalSpace.mk' ZModel x (c • z)) =
        c ^ 2 * q (Bundle.TotalSpace.mk' ZModel x z))
    {K : Set M} (hK : IsCompact K) :
    IsCompact {p : Bundle.TotalSpace ZModel Z | p.proj ∈ K ∧ q p = 1} := by
  let e (x : M) := trivializationAt ZModel Z x
  have hxbase : ∀ x : M, x ∈ (e x).baseSet := fun x =>
    FiberBundle.mem_baseSet_trivializationAt' x
  choose C hCcompact hxC hCe using fun x : M =>
    exists_compact_subset (e x).open_baseSet (hxbase x)
  have hlocal : ∀ x : M, ∃ L : Set (Bundle.TotalSpace ZModel Z),
      IsCompact L ∧ {p | p.proj ∈ C x ∧ q p = 1} ⊆ L := by
    intro x
    exact exists_isCompact_superset_quadratic_level_local
      q hqcont hqpos hqsmul (hCcompact x) (e x) (hCe x)
  choose L hLcompact hLsup using hlocal
  obtain ⟨t, _, hKt⟩ := hK.elim_nhds_subcover
    (fun x => interior (C x)) (fun x _ => isOpen_interior.mem_nhds (hxC x))
  let Lall : Set (Bundle.TotalSpace ZModel Z) := ⋃ x ∈ t, L x
  have hLallCompact : IsCompact Lall :=
    t.isCompact_biUnion fun x _ => hLcompact x
  have hsub : {p : Bundle.TotalSpace ZModel Z | p.proj ∈ K ∧ q p = 1} ⊆ Lall := by
    intro p hp
    obtain ⟨x, hxt, hpx⟩ := Set.mem_iUnion₂.mp (hKt hp.1)
    exact Set.mem_iUnion₂.mpr ⟨x, hxt,
      hLsup x ⟨interior_subset hpx, hp.2⟩⟩
  have hbaseClosed : IsClosed {p : Bundle.TotalSpace ZModel Z | p.proj ∈ K} :=
    hK.isClosed.preimage (FiberBundle.continuous_proj ZModel Z)
  have hlevelClosed : IsClosed {p : Bundle.TotalSpace ZModel Z | q p = 1} :=
    isClosed_eq hqcont continuous_const
  exact hLallCompact.of_isClosed_subset (hbaseClosed.inter hlevelClosed) hsub

abbrev HarnackCarrierModel :=
  HamiltonHarnackTwoForm E × Tensor0SModel 1 Real E

abbrev HarnackCarrierFiber (x : M) :=
  HamiltonHarnackTwoForm (TangentSpace I x) × Tensor0SSpace 1 I x

abbrev HarnackCarrierTotal :=
  Bundle.TotalSpace (HarnackCarrierModel (E := E))
    (HarnackCarrierFiber (E := E) (I := I) (M := M))

noncomputable instance harnackTwoFormModelFiniteDimensional :
    FiniteDimensional Real (HamiltonHarnackTwoForm E) := by
  let _ : FiniteDimensional Real
      (ContinuousMultilinearMap Real (fun _ : Fin 2 ↦ E) Real) :=
    DifferentialGeometry.Tensor.Multilinear.continuousMultilinearMap_finiteDimensional 2
  exact FiniteDimensional.of_injective
    ContinuousAlternatingMap.toContinuousMultilinearMapLinear
    ContinuousAlternatingMap.toContinuousMultilinearMap_injective

theorem harnackCarrierModel_finrank_pos
    [NeZero (Module.finrank Real E)] :
    0 < Module.finrank Real (HarnackCarrierModel (E := E)) := by
  rw [Module.finrank_prod,
    DifferentialGeometry.Tensor.Multilinear.finrank_continuousMultilinearMap]
  have hE : 0 < Module.finrank Real E :=
    Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E))
  simpa [pow_one] using
    Nat.add_pos_right (Module.finrank Real (HamiltonHarnackTwoForm E)) hE

theorem harnackCarrierModel_nontrivial
    [NeZero (Module.finrank Real E)] :
    Nontrivial (HarnackCarrierModel (E := E)) :=
  Module.nontrivial_of_finrank_pos (R := Real)
    harnackCarrierModel_finrank_pos

private abbrev HarnackTwoFormTotal :=
  Bundle.TotalSpace (HamiltonHarnackTwoForm E)
    (fun x : M => HamiltonHarnackTwoForm (TangentSpace I x))

private def harnackTwoFormToTensorTotal
    (p : HarnackTwoFormTotal (E := E) (I := I) (M := M)) :
    Bundle.TotalSpace (Tensor0SModel 2 Real E)
      (fun x : M => Tensor0SSpace 2 I x) :=
  Bundle.TotalSpace.mk' (Tensor0SModel 2 Real E) p.proj
    (HamiltonHarnackTwoForm.toTensor0S (I := I) p.2)

theorem HamiltonHarnack.harnackTwoFormToTensorTotal_continuous :
    Continuous
      (harnackTwoFormToTensorTotal (E := E) (I := I) (M := M)) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [FiberBundle.continuousAt_totalSpace]
  constructor
  · exact (FiberBundle.continuous_proj (HamiltonHarnackTwoForm E)
      (fun x : M => HamiltonHarnackTwoForm (TangentSpace I x))).continuousAt
  · let ea := trivializationAt (HamiltonHarnackTwoForm E)
      (fun x : M => HamiltonHarnackTwoForm (TangentSpace I x)) p₀.proj
    let et := trivializationAt (Tensor0SModel 2 Real E)
      (fun x : M => Tensor0SSpace 2 I x) p₀.proj
    have hea : ContinuousAt
        (fun p : HarnackTwoFormTotal (E := E) (I := I) (M := M) =>
          (ea p).2) p₀ := by
      exact (FiberBundle.continuousAt_totalSpace (HamiltonHarnackTwoForm E)
        (fun p : HarnackTwoFormTotal (E := E) (I := I) (M := M) => p)).1
          continuousAt_id |>.2
    have heq :
        (fun p : HarnackTwoFormTotal (E := E) (I := I) (M := M) =>
          (et (harnackTwoFormToTensorTotal
            (E := E) (I := I) (M := M) p)).2) =
        fun p => (ea p).2.toContinuousMultilinearMap := by
      funext p
      ext v
      change HamiltonHarnackTwoForm.toTensor0S (I := I) p.2
          (fun i => (trivializationAt E (TangentSpace I : M → Type _) p₀.proj).symmL
            Real p.proj (v i)) = _
      change p.2 (fun i =>
          (trivializationAt E (TangentSpace I : M → Type _) p₀.proj).symmL
            Real p.proj (v i)) = _
      have heaApply :=
        FiberBundle.trivializationAt_continuousAlternatingMap_apply
          (F₁ := E) (E₁ := (TangentSpace I : M → Type _))
          (F₂ := Real) (E₂ := Bundle.Trivial M Real)
          p₀.proj p
      change ea p = _ at heaApply
      rw [congrArg Prod.snd heaApply]
      simp [ContinuousAlternatingMap.inCoordinates]
      congr 1
    change ContinuousAt
      (fun p : HarnackTwoFormTotal (E := E) (I := I) (M := M) =>
        (et (harnackTwoFormToTensorTotal
          (E := E) (I := I) (M := M) p)).2) p₀
    rw [heq]
    exact ContinuousAlternatingMap.continuous_toContinuousMultilinearMap.continuousAt.comp hea

open HamiltonHarnack

theorem HamiltonHarnack.harnackCarrier_first_continuous :
    Continuous
      (fun p : HarnackCarrierTotal (E := E) (I := I) (M := M) =>
        (Bundle.TotalSpace.mk' (HamiltonHarnackTwoForm E) p.proj p.2.1 :
          HarnackTwoFormTotal (E := E) (I := I) (M := M))) := by
  have hdiag := FiberBundle.Prod.isInducing_diag
    (HamiltonHarnackTwoForm E)
    (fun x : M => HamiltonHarnackTwoForm (TangentSpace I x))
    (Tensor0SModel 1 Real E) (fun x : M => Tensor0SSpace 1 I x)
  exact continuous_fst.comp hdiag.continuous

theorem HamiltonHarnack.harnackCarrier_second_continuous :
    Continuous
      (fun p : HarnackCarrierTotal (E := E) (I := I) (M := M) =>
        (Bundle.TotalSpace.mk' (Tensor0SModel 1 Real E) p.proj p.2.2 :
          Bundle.TotalSpace (Tensor0SModel 1 Real E)
            (fun x : M => Tensor0SSpace 1 I x))) := by
  have hdiag := FiberBundle.Prod.isInducing_diag
    (HamiltonHarnackTwoForm E)
    (fun x : M => HamiltonHarnackTwoForm (TangentSpace I x))
    (Tensor0SModel 1 Real E) (fun x : M => Tensor0SSpace 1 I x)
  exact continuous_snd.comp hdiag.continuous

def harnackCarrierNormSq
    (g : SmoothRiemannianMetric I M)
    (p : HarnackCarrierTotal (E := E) (I := I) (M := M)) : Real :=
  normSq0S (I := I) g p.proj 2 p.2.1.toTensor0S +
    normSq0S (I := I) g p.proj 1 p.2.2

theorem harnackCarrierNormSq_continuous
    (g : SmoothRiemannianMetric I M) :
    Continuous (harnackCarrierNormSq (E := E) (I := I) (M := M) g) := by
  have hq2 := (normSq0S_total_cont (I := I) (M := M) (s := 2) g).comp
    (harnackTwoFormToTensorTotal_continuous.comp
      harnackCarrier_first_continuous)
  have hq1 := (normSq0S_total_cont (I := I) (M := M) (s := 1) g).comp
    harnackCarrier_second_continuous
  exact hq2.add hq1

omit [FiniteDimensional Real E] in
theorem HamiltonHarnack.harnackTwoForm_toTensor0S_ne_zero
    {x : M} {U : HamiltonHarnackTwoForm (TangentSpace I x)}
    (hU : U ≠ 0) :
    U.toTensor0S ≠ 0 := by
  intro hzero
  apply hU
  apply HamiltonHarnackTwoForm.toTensor0S_injective (I := I)
  rw [hzero]
  have h := HamiltonHarnackTwoForm.toTensor0S_smul
    (I := I) (M := M) (x := x) 0 U
  simpa using h.symm

theorem harnackCarrierNormSq_pos
    (g : SmoothRiemannianMetric I M)
    (p : HarnackCarrierTotal (E := E) (I := I) (M := M))
    (hp : p.2 ≠ 0) :
    0 < harnackCarrierNormSq (E := E) (I := I) (M := M) g p := by
  by_cases hfirst : p.2.1 = 0
  · have hsecond : p.2.2 ≠ 0 := by
      intro hsecond
      apply hp
      ext <;> simp_all
    exact add_pos_of_nonneg_of_pos
      (normSq0S_nonneg (I := I) g p.proj 2 p.2.1.toTensor0S)
      ((tensor0SMetricData (I := I) g p.proj 1).inner_pos_of_ne_zero hsecond)
  · exact add_pos_of_pos_of_nonneg
      ((tensor0SMetricData (I := I) g p.proj 2).inner_pos_of_ne_zero
        (harnackTwoForm_toTensor0S_ne_zero (I := I) hfirst))
      (normSq0S_nonneg (I := I) g p.proj 1 p.2.2)

theorem harnackCarrierNormSq_smul
    (g : SmoothRiemannianMetric I M) (x : M) (c : Real)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x) :
    harnackCarrierNormSq (E := E) (I := I) (M := M) g
        (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x (c • z)) =
      c ^ 2 * harnackCarrierNormSq (E := E) (I := I) (M := M) g
        (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x z) := by
  change normSq0S (I := I) g x 2 (c • z.1).toTensor0S +
      normSq0S (I := I) g x 1 (c • z.2) =
    c ^ 2 * (normSq0S (I := I) g x 2 z.1.toTensor0S +
      normSq0S (I := I) g x 1 z.2)
  rw [HamiltonHarnackTwoForm.toTensor0S_smul]
  have h2 := Tensor0SBundle.normSq0S_smul (I := I) g c z.1.toTensor0S
  have h1 := Tensor0SBundle.normSq0S_smul (I := I) g c z.2
  rw [h2, h1]
  ring

theorem harnackCarrierNormSq_level_isCompact
    [NeZero (Module.finrank Real E)] [T2Space M]
    (g : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) :
    IsCompact
      {p : HarnackCarrierTotal (E := E) (I := I) (M := M) |
        p.proj ∈ K ∧
          harnackCarrierNormSq (E := E) (I := I) (M := M) g p = 1} := by
  let _ : Nontrivial (HarnackCarrierModel (E := E)) :=
    harnackCarrierModel_nontrivial
  let _ : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional I
  exact quadratic_level_isCompact
    (harnackCarrierNormSq (E := E) (I := I) (M := M) g)
    (harnackCarrierNormSq_continuous (E := E) (I := I) (M := M) g)
    (harnackCarrierNormSq_pos (E := E) (I := I) (M := M) g)
    (harnackCarrierNormSq_smul (E := E) (I := I) (M := M) g)
    hK

theorem harnackCarrierNormSq_time_level_isCompact
    [NeZero (Module.finrank Real E)] [T2Space M]
    (g : SmoothRiemannianMetric I M)
    {T : Set Real} (hT : IsCompact T)
    {K : Set M} (hK : IsCompact K) :
    IsCompact
      {q : {t : Real // t ∈ T} ×
          HarnackCarrierTotal (E := E) (I := I) (M := M) |
        q.2.proj ∈ K ∧
          harnackCarrierNormSq (E := E) (I := I) (M := M) g q.2 = 1} := by
  let : CompactSpace {t : Real // t ∈ T} :=
    isCompact_iff_compactSpace.mp hT
  have hcarrier := harnackCarrierNormSq_level_isCompact
    (E := E) (I := I) (M := M) g hK
  have hprod : IsCompact
      ((Set.univ : Set {t : Real // t ∈ T}) ×ˢ
        {p : HarnackCarrierTotal (E := E) (I := I) (M := M) |
          p.proj ∈ K ∧
            harnackCarrierNormSq (E := E) (I := I) (M := M) g p = 1}) :=
    isCompact_univ.prod hcarrier
  convert hprod using 1
  ext q
  simp

end DifferentialGeometry.PDE.RicciFlow
