/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Calculus.SmoothCutoff
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartFrame.RicciIdentitySmoothFrame
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.InnerLowerBound
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private lemma exists_chartCutoff (α : M) :
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ (chartAt H α).source ∧
      tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆
        interior {x | η x = 1} ∧ range η ⊆ Icc 0 1 :=
  SmoothCutoff.exists_compact_contMDiff_one_near I (isClosed_tsupport _).isCompact
    (chartAt H α).open_source ((chartAtlasPOU_isSubordinate I M) α)

private noncomputable def chartCutoff (α : M) : M → ℝ :=
  (exists_chartCutoff (I := I) α).choose

noncomputable def chartFrameNormGlobalSmooth
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := by
  classical
  set u : Set M := (chartAt H α).source with hu_def
  have hu_open : IsOpen u := (chartAt H α).open_source
  have hη := (exists_chartCutoff (I := I) α).choose_spec
  have hψ_tsupport_subset_u : tsupport (chartCutoff (I := I) α) ⊆ u := hη.2.2.1
  have hψ_smoothOn : ContMDiffOn I 𝓘(ℝ) ∞ (chartCutoff (I := I) α) u :=
    hη.1.contMDiffOn
  have hs_smoothOn : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b : M => chartFrameNorm (I := I) g α i b)) u := by
    rw [show u = (trivializationAt E (TangentSpace I) α).baseSet from rfl]
    exact chartFrameNorm_contMDiffOn (I := I) g α i
  have h := ContMDiffOn.smul_section_of_tsupport (𝕜 := ℝ) (n := ∞)
    (V := TangentSpace I) hψ_smoothOn hu_open hψ_tsupport_subset_u hs_smoothOn
  refine ⟨fun b : M =>
    chartCutoff (I := I) (M := M) α b • chartFrameNorm (I := I) g α i b, ?_⟩
  exact h

omit [I.Boundaryless] in
theorem chartFrameNormGlobalSmooth_eq_chartFrameNorm_on_pouTsupportNeighborhood
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    ∃ U : Set M, IsOpen U ∧
      tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆ U ∧
      U ⊆ (chartAt H α).source ∧
      ∀ b ∈ U, (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b =
        chartFrameNorm (I := I) g α i b := by
  let η := chartCutoff (I := I) α
  have hη := (exists_chartCutoff (I := I) α).choose_spec
  refine ⟨interior {x | η x = 1}, isOpen_interior, hη.2.2.2.1, ?_, ?_⟩
  · intro b hb
    apply hη.2.2.1
    apply subset_tsupport
    have h : η b = 1 := interior_subset (s := {x | η x = 1}) hb
    change η b ≠ 0
    rw [h]
    exact one_ne_zero
  · intro b hb
    have h : η b = 1 := interior_subset (s := {x | η x = 1}) hb
    change η b • _ = _
    rw [h, one_smul]

omit [I.Boundaryless] in
theorem chartFrameNormGlobalSmooth_orthonormal_on_pouTsupportGoodSet
    (g : SmoothRiemannianMetric I M) (α : M)
    {b : M}
    (hb : b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          chartLeviCivitaGoodSet (I := I) α)
    (i j : Fin (Module.finrank ℝ E)) :
    g.inner b
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α j).toFun b) =
      if i = j then 1 else 0 := by
  classical
  obtain ⟨U_i, _hU_i_open, htsupp_U_i, hU_i_source, hU_eq_i⟩ :=
    chartFrameNormGlobalSmooth_eq_chartFrameNorm_on_pouTsupportNeighborhood
      (I := I) (M := M) g α i
  obtain ⟨U_j, _hU_j_open, htsupp_U_j, _hU_j_source, hU_eq_j⟩ :=
    chartFrameNormGlobalSmooth_eq_chartFrameNorm_on_pouTsupportNeighborhood
      (I := I) (M := M) g α j
  have hb_pou : b ∈ tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) := hb.1
  have hb_U_i : b ∈ U_i := htsupp_U_i hb_pou
  have hb_U_j : b ∈ U_j := htsupp_U_j hb_pou
  have hb_source : b ∈ (chartAt H α).source := hU_i_source hb_U_i
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact hb_source
  have h_eq_i : (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b =
      chartFrameNorm (I := I) g α i b := hU_eq_i b hb_U_i
  have h_eq_j : (chartFrameNormGlobalSmooth (I := I) (M := M) g α j).toFun b =
      chartFrameNorm (I := I) g α j b := hU_eq_j b hb_U_j
  rw [h_eq_i, h_eq_j]
  exact chartFrameNorm_orthonormal (I := I) g α hb_base i j

end Elliptic
end Analysis
end DifferentialGeometry
