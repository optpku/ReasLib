/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Manifold Topology ContDiff ENNReal

open DifferentialGeometry.Geometry.Curvature.CovariantDerivative

namespace DifferentialGeometry
namespace CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ricCovTower_pullback
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N) (s : ℕ) (x : M)
    (slots : Fin (2 + s) → TangentSpace I x) :
    ricCovTower (I := I) (Diffeomorph.pullbackMetric (I := I) g Φ)
        (Diffeomorph.pullbackMetric (I := I) g Φ) s x slots
      = ricCovTower (I := I) g g s (Φ x)
          (fun q => mfderiv I I (Φ : M → N) x (slots q)) := by
  have hpb := covDerivOfField_pullback (I := I) g Φ
    (CovariantDerivative.ricciSection (I := I)
      (leviCivitaConnectionOfMetric (I := I) (Diffeomorph.pullbackMetric (I := I) g Φ))
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally (I := I)
        (Diffeomorph.pullbackMetric (I := I) g Φ)))
    (CovariantDerivative.ricciSection (I := I)
      (leviCivitaConnectionOfMetric (I := I) g)
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally (I := I) g))
    (ricciSection_pullback (I := I) g Φ) s x (slots ∘ (finCongr (Nat.add_comm 2 s)).symm)
  simp only [covDerivOfField_eq_iterCov, Tensor0SBundle.Tensor0SField.domDomCongr_apply] at hpb
  simp [Function.comp] at hpb
  exact hpb

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ricCovTower_normSq0S_pullback
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N) (s : ℕ) (x : M) :
    Tensor0SBundle.normSq0S (I := I) (Diffeomorph.pullbackMetric (I := I) g Φ) x (2 + s)
        (ricCovTower (I := I) (Diffeomorph.pullbackMetric (I := I) g Φ)
          (Diffeomorph.pullbackMetric (I := I) g Φ) s x)
      = Tensor0SBundle.normSq0S (I := I) g (Φ x) (2 + s)
          (ricCovTower (I := I) g g s (Φ x)) := by
  obtain ⟨B, hB⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (Diffeomorph.pullbackMetric (I := I) g Φ) x
  exact normSq0S_pullback_eval_of_orthonormal (I := I) g Φ x (2 + s) B hB
    (ricCovTower (I := I) (Diffeomorph.pullbackMetric (I := I) g Φ)
      (Diffeomorph.pullbackMetric (I := I) g Φ) s x)
    (ricCovTower (I := I) g g s (Φ x))
    (fun slots => ricCovTower_pullback (I := I) g Φ s x slots)

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem movingShiBoundOn_pullback
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    (gSeq : ℕ → ℝ → SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N)
    (U : Set N) (β ψ : ℝ) (Nord : ℕ) (KShi : ℝ) (V : Set M)
    (hV : ∀ x ∈ V, Φ x ∈ U)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq Nord KShi) :
    MovingShiBoundOn (I := I) V β ψ
      (fun i t => Diffeomorph.pullbackMetric (I := I) (gSeq i t) Φ) Nord KShi := by
  intro s hs i t ht x hx
  rw [ricCovTower_normSq0S_pullback (I := I) (gSeq i t) Φ s x]
  exact hShi s hs i t ht (Φ x) (hV x hx)

end CheegerGromovCompactness
end DifferentialGeometry

end
