/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.InnerProductSpace.WeightedL2
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Scalar.EigenBasis
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Hs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.Spectral

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def scalarSobolevWeight {g : SmoothRiemannianMetric I M}
    (i : EigenIdx (I := I) (M := M) g) (σ : ℝ) : ℝ :=
  (1 + EigenIdx.lambda (I := I) (M := M) i) ^ σ

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma one_le_one_add_lambda {g : SmoothRiemannianMetric I M}
    (i : EigenIdx (I := I) (M := M) g) :
    (1 : ℝ) ≤ 1 + EigenIdx.lambda (I := I) (M := M) i := by
  have h := EigenIdx.lambda_nonneg (I := I) (M := M) i
  linarith

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma scalarSobolevWeight_pos {g : SmoothRiemannianMetric I M}
    (i : EigenIdx (I := I) (M := M) g) (σ : ℝ) :
    0 < scalarSobolevWeight (I := I) (M := M) i σ := by
  unfold scalarSobolevWeight
  have h : (1 : ℝ) ≤ 1 + EigenIdx.lambda (I := I) (M := M) i :=
    one_le_one_add_lambda (I := I) (M := M) i
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos h) σ

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma scalarSobolevWeight_nonneg {g : SmoothRiemannianMetric I M}
    (i : EigenIdx (I := I) (M := M) g) (σ : ℝ) :
    0 ≤ scalarSobolevWeight (I := I) (M := M) i σ :=
  (scalarSobolevWeight_pos (I := I) (M := M) i σ).le

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma one_le_scalarSobolevWeight {g : SmoothRiemannianMetric I M}
    (i : EigenIdx (I := I) (M := M) g) {σ : ℝ} (hσ : 0 ≤ σ) :
    1 ≤ scalarSobolevWeight (I := I) (M := M) i σ := by
  unfold scalarSobolevWeight
  exact Real.one_le_rpow (one_le_one_add_lambda (I := I) (M := M) i) hσ

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma scalarSobolevWeight_zero {g : SmoothRiemannianMetric I M}
    (i : EigenIdx (I := I) (M := M) g) :
    scalarSobolevWeight (I := I) (M := M) i (0 : ℝ) = 1 := by
  unfold scalarSobolevWeight
  exact Real.rpow_zero _

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma sq_sqrt_scalarSobolevWeight {g : SmoothRiemannianMetric I M}
    (i : EigenIdx (I := I) (M := M) g) (σ : ℝ) :
    Real.sqrt (scalarSobolevWeight (I := I) (M := M) i σ) ^ 2 =
      scalarSobolevWeight (I := I) (M := M) i σ :=
  Real.sq_sqrt (scalarSobolevWeight_nonneg (I := I) (M := M) i σ)

def scalarL2Coeff {g : SmoothRiemannianMetric I M}
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (i : EigenIdx (I := I) (M := M) g) : ℝ :=
  (resolventHilbertEigenbasisSigma (I := I) (M := M) g).repr u i

structure ScalarHs (g : SmoothRiemannianMetric I M) (σ : ℝ) where
  coeff : EigenIdx (I := I) (M := M) g → ℝ
  weighted_summable :
    Summable (fun i => scalarSobolevWeight (I := I) (M := M) i σ *
      (coeff i) ^ 2)

namespace ScalarHs

variable {g : SmoothRiemannianMetric I M} {σ : ℝ}

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[ext] lemma ext {S T : ScalarHs (I := I) (M := M) g σ}
    (h : S.coeff = T.coeff) : S = T := by
  cases S; cases T; cases h; rfl

instance : Zero (ScalarHs (I := I) (M := M) g σ) where
  zero := ⟨fun _ => 0, by simp⟩

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma zero_coeff :
    (0 : ScalarHs (I := I) (M := M) g σ).coeff =
      (fun _ => 0) := rfl

instance : Add (ScalarHs (I := I) (M := M) g σ) where
  add S T := ⟨fun i => S.coeff i + T.coeff i,
    Summable.weighted_add_sq (fun i => scalarSobolevWeight_nonneg (I := I) (M := M) i σ)
      S.weighted_summable T.weighted_summable⟩

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma add_coeff
    (S T : ScalarHs (I := I) (M := M) g σ) :
    (S + T).coeff = (fun i => S.coeff i + T.coeff i) := rfl

instance : Neg (ScalarHs (I := I) (M := M) g σ) where
  neg S := ⟨fun i => -S.coeff i, by simpa only [neg_sq] using S.weighted_summable⟩

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma neg_coeff (S : ScalarHs (I := I) (M := M) g σ) :
    (-S).coeff = (fun i => -S.coeff i) := rfl

instance : Sub (ScalarHs (I := I) (M := M) g σ) where
  sub S T := ⟨fun i => S.coeff i - T.coeff i,
    Summable.weighted_sub_sq (fun i => scalarSobolevWeight_nonneg (I := I) (M := M) i σ)
      S.weighted_summable T.weighted_summable⟩

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma sub_coeff
    (S T : ScalarHs (I := I) (M := M) g σ) :
    (S - T).coeff = (fun i => S.coeff i - T.coeff i) := rfl

instance : SMul ℝ (ScalarHs (I := I) (M := M) g σ) where
  smul c S := ⟨fun i => c * S.coeff i, Summable.weighted_const_mul_sq c S.weighted_summable⟩

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma smul_coeff (c : ℝ)
    (S : ScalarHs (I := I) (M := M) g σ) :
    (c • S).coeff = (fun i => c * S.coeff i) := rfl

instance : AddCommGroup (ScalarHs (I := I) (M := M) g σ) where
  add_assoc S T U := by ext i; simp [add_assoc]
  zero_add S := by ext i; simp
  add_zero S := by ext i; simp
  add_comm S T := by ext i; simp [add_comm]
  neg_add_cancel S := by ext i; simp
  sub_eq_add_neg S T := by ext i; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ (ScalarHs (I := I) (M := M) g σ) where
  one_smul S := by ext i; simp
  mul_smul a b S := by ext i; simp [mul_assoc]
  smul_zero c := by ext i; simp
  smul_add c S T := by ext i; simp [mul_add]
  add_smul a b S := by ext i; simp [add_mul]
  zero_smul S := by ext i; simp

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma weightedProd_summable
    (S T : ScalarHs (I := I) (M := M) g σ) :
    Summable (fun i : EigenIdx (I := I) (M := M) g =>
      scalarSobolevWeight (I := I) (M := M) i σ *
        (S.coeff i * T.coeff i)) := by
  exact Summable.weighted_mul_of_sq (fun i => scalarSobolevWeight_nonneg (I := I) (M := M) i σ)
    S.weighted_summable T.weighted_summable

def innerFun (S T : ScalarHs (I := I) (M := M) g σ) : ℝ :=
  ∑' i, scalarSobolevWeight (I := I) (M := M) i σ *
    (S.coeff i * T.coeff i)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma innerFun_self (T : ScalarHs (I := I) (M := M) g σ) :
    innerFun (I := I) (M := M) T T =
      ∑' i, scalarSobolevWeight (I := I) (M := M) i σ *
        (T.coeff i) ^ 2 := by
  simp only [innerFun, sq]

/-- Spectral coordinates with the Sobolev weight at order σ. -/
def coordinates : WeightedL2Coordinates (ScalarHs (I := I) (M := M) g σ)
    (EigenIdx (I := I) (M := M) g) where
  weight i := scalarSobolevWeight (I := I) (M := M) i σ
  pos i := scalarSobolevWeight_pos (I := I) (M := M) i σ
  coeff := { toFun := coeff, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  injective := fun _ _ h => ext h
  summable x := x.weighted_summable

@[reducible] def innerCore :
    InnerProductSpace.Core ℝ
      (ScalarHs (I := I) (M := M) g σ) :=
  (coordinates (I := I) (M := M) (g := g) (σ := σ)).innerCore

instance instNormedAddCommGroup :
    NormedAddCommGroup (ScalarHs (I := I) (M := M) g σ) :=
  InnerProductSpace.Core.toNormedAddCommGroup
    (cd := innerCore (I := I) (M := M) (g := g) (σ := σ))

instance instInnerProductSpace :
    InnerProductSpace ℝ (ScalarHs (I := I) (M := M) g σ) :=
  InnerProductSpace.ofCore
    (innerCore (I := I) (M := M) (g := g) (σ := σ)).1

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma inner_def (S T : ScalarHs (I := I) (M := M) g σ) :
    (inner ℝ S T : ℝ) =
      ∑' i, scalarSobolevWeight (I := I) (M := M) i σ *
        (S.coeff i * T.coeff i) := rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma inner_self_eq (T : ScalarHs (I := I) (M := M) g σ) :
    (inner ℝ T T : ℝ) =
      ∑' i, scalarSobolevWeight (I := I) (M := M) i σ *
        (T.coeff i) ^ 2 :=
  innerFun_self (I := I) (M := M) T

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem norm_sq_eq_tsum
    (T : ScalarHs (I := I) (M := M) g σ) :
    ‖T‖ ^ 2 =
      ∑' i, scalarSobolevWeight (I := I) (M := M) i σ *
        (T.coeff i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_self_eq]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem norm_eq_sqrt_tsum
    (T : ScalarHs (I := I) (M := M) g σ) :
    ‖T‖ =
      Real.sqrt (∑' i, scalarSobolevWeight (I := I) (M := M) i σ *
        (T.coeff i) ^ 2) := by
  rw [← norm_sq_eq_tsum]
  exact (Real.sqrt_sq (norm_nonneg T)).symm

end ScalarHs

namespace ScalarHs

variable {g : SmoothRiemannianMetric I M} {σ : ℝ}

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma rescale_memℓp (T : ScalarHs (I := I) (M := M) g σ) :
    Memℓp (fun i : EigenIdx (I := I) (M := M) g =>
      Real.sqrt (scalarSobolevWeight (I := I) (M := M) i σ) *
        T.coeff i) 2 := by
  exact (memℓp_two_sqrt_mul_iff (fun i => scalarSobolevWeight_nonneg (I := I) (M := M) i σ)).mpr T.weighted_summable

def rescaleToL2 (T : ScalarHs (I := I) (M := M) g σ) :
    lp (fun _ : EigenIdx (I := I) (M := M) g => ℝ) 2 :=
  ⟨fun i => Real.sqrt (scalarSobolevWeight (I := I) (M := M) i σ) *
      T.coeff i, rescale_memℓp (I := I) (M := M) T⟩

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma rescaleToL2_apply
    (T : ScalarHs (I := I) (M := M) g σ)
    (i : EigenIdx (I := I) (M := M) g) :
    (rescaleToL2 (I := I) (M := M) T : _ → ℝ) i =
      Real.sqrt (scalarSobolevWeight (I := I) (M := M) i σ) *
        T.coeff i := rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma rescaleFromL2_weighted_summable
    (f : lp (fun _ : EigenIdx (I := I) (M := M) g => ℝ) 2) :
    Summable (fun i : EigenIdx (I := I) (M := M) g =>
      scalarSobolevWeight (I := I) (M := M) i σ *
        ((Real.sqrt (scalarSobolevWeight (I := I) (M := M) i σ))⁻¹ *
          (f : _ → ℝ) i) ^ 2) := by
  exact lp.summable_weighted_inv_sqrt_mul_sq f (fun i => scalarSobolevWeight_pos (I := I) (M := M) i σ)

def rescaleFromL2
    (f : lp (fun _ : EigenIdx (I := I) (M := M) g => ℝ) 2) :
    ScalarHs (I := I) (M := M) g σ where
  coeff i := (Real.sqrt (scalarSobolevWeight (I := I) (M := M) i σ))⁻¹ *
    (f : _ → ℝ) i
  weighted_summable := rescaleFromL2_weighted_summable (I := I) (M := M) f

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma rescaleFromL2_coeff
    (f : lp (fun _ : EigenIdx (I := I) (M := M) g => ℝ) 2)
    (i : EigenIdx (I := I) (M := M) g) :
    (rescaleFromL2 (I := I) (M := M) (g := g) (σ := σ) f).coeff i =
      (Real.sqrt (scalarSobolevWeight (I := I) (M := M) i σ))⁻¹ *
        (f : _ → ℝ) i := rfl

def rescaleEquivL2 :
    ScalarHs (I := I) (M := M) g σ ≃ₗᵢ[ℝ]
      lp (fun _ : EigenIdx (I := I) (M := M) g => ℝ) 2 :=
  (coordinates (I := I) (M := M) (g := g) (σ := σ)).rescaleEquiv
    (fun T => norm_sq_eq_tsum (I := I) (M := M) T)
    (rescaleFromL2 (I := I) (M := M)) (fun _ _ => rfl)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma rescaleEquivL2_apply
    (T : ScalarHs (I := I) (M := M) g σ) :
    (rescaleEquivL2 (I := I) (M := M) (g := g) (σ := σ) T : _ → ℝ) =
      (fun i => Real.sqrt (scalarSobolevWeight (I := I) (M := M) i σ) *
        T.coeff i) := rfl

instance instCompleteSpace :
    CompleteSpace (ScalarHs (I := I) (M := M) g σ) :=
  (rescaleEquivL2 (I := I) (M := M)
    (g := g) (σ := σ)).toIsometryEquiv.completeSpace

end ScalarHs

abbrev HkScalar (g : SmoothRiemannianMetric I M) (k : ℕ) : Type _ :=
  ScalarHs (I := I) (M := M) g (k : ℝ)

end Hs
end Sobolev
end Analysis
end DifferentialGeometry

end
