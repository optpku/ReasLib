/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.Parametric
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Pairing.FiniteSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem cc_a1_uniform
    (q : SmoothRiemannianMetric I M)
    (ζ : ℝ → C^∞⟮I, M; ℝ⟯) {R K : Set ℝ}
    (hK : IsCompact K) (hKR : K ⊆ R)
    (hζ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => (ζ p.2 : M → ℝ) p.1)
      ((Set.univ : Set M) ×ˢ R)) (n : ℕ) :
    ∃ Cmid : ℝ, 0 ≤ Cmid ∧
      ∀ t, t ∈ K →
        ∀ (S : Finset
            (DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
              (I := I) (M := M) q 0 0))
          (T : TensorHs (I := I) (M := M) q 0 0 0)
          (hT : (Function.support T.coeff).Finite),
          hT.toFinset ⊆ S →
            2 * ∑ i ∈ S,
                tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                  (T.coeff i *
                    tensorL2Coeff (I := I) (M := M)
                      (tensorResolventL2_isCompactOperator
                        (I := I) (M := M) q 0 0)
                      (SmoothCcTensor.toL2
                        (scalarSmul (I := I) (M := M) q 0 0 (ζ t)
                          (tensorHsSmoothRepr (I := I) (M := M) T hT))) i) ≤
              ((1 : ℝ) / 4) *
                  (∑ i ∈ S,
                    tensorSobolevWeight (I := I) (M := M) i
                        ((n + 1 : ℕ) : ℝ) *
                      (T.coeff i) ^ 2) +
                Cmid *
                  (∑ i ∈ S,
                    tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                      (T.coeff i) ^ 2) := by
  classical
  obtain ⟨P, hP_nn, hpair⟩ :=
    iterL_smul_uniform (I := I) (M := M) q n ζ hK hKR hζ
  obtain ⟨D, hD, hfinite⟩ := finite_cc_energy_le q 0 n (le_refl (0 : ℝ)) hP_nn
    (show (0 : ℝ) < 1 / 8 by norm_num)
  rw [show 2 * ((0 : ℝ) + 1 / 8) = 1 / 4 by norm_num] at hfinite
  refine ⟨D, hD, fun t ht S T hT hsub => hfinite S T hT hsub _ ?_⟩
  dsimp only
  rw [zero_mul, zero_add, mul_comm (∑ _ ∈ Finset.range (n + 1), _)]
  exact (le_abs_self _).trans (hpair t ht _)

end DifferentialGeometry.Analysis.Spectral

end
