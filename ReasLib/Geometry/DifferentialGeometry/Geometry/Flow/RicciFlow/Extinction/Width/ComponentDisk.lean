/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Manifold.OpenTarget
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.Plateau
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

noncomputable section

open DifferentialGeometry.Topology (closedDisk)

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

section SmoothExtension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

theorem smoothDisk_subtypeVal_iff (U : TopologicalSpace.Opens Q) (v : C(closedDisk, U)) :
    letI : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
    (∃ u : SmoothDisk (I := I) (Q := U), u.map = v) ↔
      ∃ u : SmoothDisk (I := I) (Q := Q), ∀ z, u.map z = (v z : Q) := by
  classical
  let : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
  constructor
  · rintro ⟨u, hu⟩
    let w : C(closedDisk, Q) := ⟨fun z => (v z : Q), continuous_subtype_val.comp v.continuous⟩
    have hwsmooth : ∀ z : closedDisk, Nonempty (DiskLocalExtension (I := I) w z) := by
      intro z
      obtain ⟨F⟩ := u.smooth z
      refine ⟨{
        map := Subtype.val ∘ F.map
        domain := F.domain
        isOpen_domain := F.isOpen_domain
        mem_domain := F.mem_domain
        smooth := (contMDiff_subtype_val (I := I) (U := U)).comp_contMDiffOn F.smooth
        agrees := ?_ }⟩
      intro y hy
      have hh := congrArg (fun z : U => (z : Q)) (F.agrees hy)
      change (F.map y : Q) = Geometry.diskExtension (Q := Q) (fun z => (v z : Q)) y
      simpa only [hu, Geometry.diskExtension_of_mem _ hy.2] using hh
    exact ⟨⟨w, hwsmooth⟩, fun _ => rfl⟩
  · rintro ⟨u, hu⟩
    have hvsmooth : ∀ z : closedDisk, Nonempty (DiskLocalExtension (I := I) v z) := by
      intro z
      obtain ⟨F⟩ := u.smooth z
      let S := F.domain ∩ F.map ⁻¹' (U : Set Q)
      have hS : IsOpen S := F.smooth.continuousOn.isOpen_inter_preimage F.isOpen_domain U.isOpen
      have hFz : F.map z = (v z : Q) := by
        calc
          F.map z = Geometry.diskExtension u.map z := F.agrees ⟨F.mem_domain, z.property⟩
          _ = u.map z := Geometry.diskExtension_coe u.map z
          _ = (v z : Q) := hu z
      have hzS : (z : ℂ) ∈ S := ⟨F.mem_domain, by
        change F.map (z : ℂ) ∈ U
        rw [hFz]
        exact (v z).property⟩
      let F0 : ℂ → U := fun y => if h : F.map y ∈ U then ⟨F.map y, h⟩ else v diskCenter
      have hF0 : EqOn (Subtype.val ∘ F0) F.map S := by
        intro y hy
        have hyU : F.map y ∈ U := hy.2
        simp only [Function.comp_apply, F0, dite_eq_left hyU]
      have hF0smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ F0 S := by
        have hcompose : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (Subtype.val ∘ F0) S :=
          (F.smooth.mono inter_subset_left).congr hF0
        intro y hy
        exact (ContMDiffWithinAt.subtypeVal_comp_iff U F0 S y).mp (hcompose y hy)
      refine ⟨{
        map := F0
        domain := S
        isOpen_domain := hS
        mem_domain := hzS
        smooth := hF0smooth
        agrees := ?_ }⟩
      intro y hy
      apply Subtype.ext
      have hFy := F.agrees ⟨hy.1.1, hy.2⟩
      have hFy' : F.map y = u.map (⟨y, hy.2⟩ : closedDisk) := by
        simpa only [Geometry.diskExtension_of_mem _ hy.2] using hFy
      have huv := hu (⟨y, hy.2⟩ : closedDisk)
      change (F0 y : Q) = ((Geometry.diskExtension (Q := U) v y : U) : Q)
      have hF0y : (F0 y : Q) = F.map y := hF0 hy.1
      rw [hF0y]
      simpa only [Geometry.diskExtension_of_mem _ hy.2] using hFy'.trans huv
    exact ⟨⟨v, hvsmooth⟩, rfl⟩

end SmoothExtension

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
