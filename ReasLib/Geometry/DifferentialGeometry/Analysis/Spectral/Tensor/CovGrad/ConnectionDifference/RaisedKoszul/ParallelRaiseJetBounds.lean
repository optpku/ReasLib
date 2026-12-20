/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.TensorSymmetrizationNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.Section
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul.CometricRaise
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Norm

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg riemannianFiberNormSq_add_expand
    riemannianFiberNormSq_smul tensorInnerPointwise_add_left tensorInnerPointwise_smul_right)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma ccTensor02SymmCovGrad3_swap12 (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) :
    domDomCongrSection g (Equiv.swap (1 : Fin 3) 2) (ccTensor02SymmCovGrad3 g T) =
      ccTensor02SymmCovGrad3 g T := by
  have h : domDomCongrSection g (Equiv.swap (0 : Fin 2) 1) (ccTensor02Symm g T) =
      ccTensor02Symm g T := by
    rw [ccTensor02Symm, domDomCongrSection_smul, domDomCongrSection_add,
      domDomCongrSection_comp, Equiv.swap_swap, domDomCongrSection_refl, add_comm]
  rw [ccTensor02SymmCovGrad3_def,
    show Equiv.swap (1 : Fin 3) 2 =
      Equiv.Perm.decomposeFin.symm (0, Equiv.swap (0 : Fin 2) 1) by decide,
    ← covGrad_domDomCongrSection, h]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The loss in the Koszul combination is the squared norm of its fully
symmetric part, with the normalization for the three cyclic images. -/
private lemma koszul_norm_identity
    (g : SmoothRiemannianMetric I M) {s : ℕ} (x : M) (a b c : TensorRSSpace 0 s I x)
    (ha : riemannianFiberNormSq g 0 s x a = riemannianFiberNormSq g 0 s x c)
    (hb : riemannianFiberNormSq g 0 s x b = riemannianFiberNormSq g 0 s x c)
    (hac : riemannianFiberNormSq g 0 s x (a + b) = riemannianFiberNormSq g 0 s x (a + c))
    (hbc : riemannianFiberNormSq g 0 s x (a + b) = riemannianFiberNormSq g 0 s x (b + c)) :
    riemannianFiberNormSq g 0 s x ((1 / 2 : ℝ) • (a + b - c)) +
      riemannianFiberNormSq g 0 s x (a + b + c) / 12 = riemannianFiberNormSq g 0 s x c := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ c]
  simp only [riemannianFiberNormSq_smul, riemannianFiberNormSq_add_expand,
    TensorRSSpace.toModel_smul, TensorRSSpace.toModel_add, tensorInnerPointwise_add_left,
    tensorInnerPointwise_smul_right] at hac hbc ⊢
  linarith only [ha, hb, hac, hbc]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- The three permutations of the symmetric gradient have equal pairwise
inner products at every jet order. Their signed half-sum is a contraction. -/
theorem riemannianFiberNormSq_iteratedCovGrad_koszulCovecCc_le_symm
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) (i : ℕ) (x : M) :
    riemannianFiberNormSq g 0 (3 + i) x
        ((iteratedCovGrad g 0 3 i (koszulCovecCc g T)).toSection x) ≤
      riemannianFiberNormSq g 0 (2 + (i + 1)) x
        ((iteratedCovGrad g 0 2 (i + 1) (ccTensor02Symm g T)).toSection x) := by
  let α := Equiv.swap (0 : Fin 3) 2
  let β := Equiv.swap (0 : Fin 3) 1
  let τ := Equiv.swap (1 : Fin 3) 2
  let C := ccTensor02SymmCovGrad3 g T
  let A := domDomCongrSection g α C
  let B := domDomCongrSection g β C
  have hτ : domDomCongrSection g τ C = C := ccTensor02SymmCovGrad3_swap12 g T
  have hα : domDomCongrSection g α B = B := by
    unfold B
    rw [domDomCongrSection_comp, show β.trans α = τ.trans β by decide,
      ← domDomCongrSection_comp, hτ]
  have hβ : domDomCongrSection g β A = A := by
    unfold A
    rw [domDomCongrSection_comp, show α.trans β = τ.trans α by decide,
      ← domDomCongrSection_comp, hτ]
  have hk : koszulCovecCc g T = (1 / 2 : ℝ) • (A + B - C) := by
    change (1 / 2 : ℝ) • (A + domDomCongrSection g (finRotate 3) C -
      domDomCongrSection g τ C) = _
    rw [show finRotate 3 = τ.trans β by decide, ← domDomCongrSection_comp, hτ]
  let F (U : SmoothCcTensor g 0 3) := (iteratedCovGrad g 0 3 i U).toSection x
  have hF (U V : SmoothCcTensor g 0 3) : F (U + V) = F U + F V := by
    unfold F
    rw [iteratedCovGrad_add, SmoothCcTensor.toSection_add]
    rfl
  have hac := riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection g β (A + C) i x
  rw [domDomCongrSection_add, hβ] at hac
  have hbc := riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection g α (B + C) i x
  rw [domDomCongrSection_add, hα, add_comm B] at hbc
  change riemannianFiberNormSq g 0 (3 + i) x (F (A + B)) =
    riemannianFiberNormSq g 0 (3 + i) x (F (A + C)) at hac
  change riemannianFiberNormSq g 0 (3 + i) x (F (A + B)) =
    riemannianFiberNormSq g 0 (3 + i) x (F (B + C)) at hbc
  rw [hF, hF] at hac hbc
  have hid := koszul_norm_identity g x (F A) (F B) (F C)
    (riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection g α C i x)
    (riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection g β C i x) hac hbc
  have he : F (koszulCovecCc g T) = (1 / 2 : ℝ) • (F A + F B - F C) := by
    unfold F
    rw [hk, iteratedCovGrad_smul, sub_eq_add_neg, iteratedCovGrad_add,
      iteratedCovGrad_add, iteratedCovGrad_neg]
    rfl
  change riemannianFiberNormSq g 0 (3 + i) x (F (koszulCovecCc g T)) ≤ _
  rw [he, ← riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs g 0 2 i (ccTensor02Symm g T) x]
  exact (le_add_of_nonneg_right (div_nonneg (riemannianFiberNormSq_nonneg g 0 (3 + i) x
    (F A + F B + F C)) (by norm_num : (0 : ℝ) ≤ 12))).trans_eq hid

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_koszulCovecCc_le_succ
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) (i : ℕ) (x : M) :
    riemannianFiberNormSq g 0 (3 + i) x
        ((iteratedCovGrad g 0 3 i (koszulCovecCc g T)).toSection x) ≤
      riemannianFiberNormSq g 0 (2 + (i + 1)) x ((iteratedCovGrad g 0 2 (i + 1) T).toSection x) :=
  (riemannianFiberNormSq_iteratedCovGrad_koszulCovecCc_le_symm g T i x).trans
    (riemannianFiberNormSq_iteratedCovGrad_tensorSymmetrization_le g T (i + 1) x)

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_iteratedCovGrad_koszulCovecCc_le
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) (i : ℕ) :
    ‖iteratedCovGrad g 0 3 i (koszulCovecCc g T)‖ ≤ ‖iteratedCovGrad g 0 2 (i + 1) T‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [one_mul] using norm_sq_le_of_riemannianFiberNormSq_le g
    (iteratedCovGrad g 0 3 i (koszulCovecCc g T)) (iteratedCovGrad g 0 2 (i + 1) T) (K := 1)
    (fun x => by
      rw [one_mul]
      exact riemannianFiberNormSq_iteratedCovGrad_koszulCovecCc_le_succ g T i x)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
