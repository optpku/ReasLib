/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.InnerProductSpace.WeightedL2
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletEigenBasis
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

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private abbrev I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def dirichletSobolevWeight {g : SmoothRiemannianMetric (I_half n) M}
    (i : DirichletLaplacianEigenIndex g) (σ : ℝ) : ℝ :=
  (1 + dirichletLaplacianEigenvalue i) ^ σ

lemma one_le_one_add_dirichletLaplacianEigenvalue {g : SmoothRiemannianMetric (I_half n) M}
    (i : DirichletLaplacianEigenIndex g) :
    (1 : ℝ) ≤ 1 + dirichletLaplacianEigenvalue i := by
  have h := dirichletLaplacianEigenvalue_nonneg i
  linarith

lemma dirichletSobolevWeight_pos {g : SmoothRiemannianMetric (I_half n) M}
    (i : DirichletLaplacianEigenIndex g) (σ : ℝ) :
    0 < dirichletSobolevWeight i σ := by
  unfold dirichletSobolevWeight
  have h : (1 : ℝ) ≤ 1 + dirichletLaplacianEigenvalue i :=
    one_le_one_add_dirichletLaplacianEigenvalue i
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos h) σ

lemma dirichletSobolevWeight_nonneg {g : SmoothRiemannianMetric (I_half n) M}
    (i : DirichletLaplacianEigenIndex g) (σ : ℝ) :
    0 ≤ dirichletSobolevWeight i σ :=
  (dirichletSobolevWeight_pos i σ).le

lemma one_le_dirichletSobolevWeight {g : SmoothRiemannianMetric (I_half n) M}
    (i : DirichletLaplacianEigenIndex g) {σ : ℝ} (hσ : 0 ≤ σ) :
    1 ≤ dirichletSobolevWeight i σ := by
  unfold dirichletSobolevWeight
  exact Real.one_le_rpow (one_le_one_add_dirichletLaplacianEigenvalue i) hσ

@[simp] lemma dirichletSobolevWeight_zero {g : SmoothRiemannianMetric (I_half n) M}
    (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i (0 : ℝ) = 1 := by
  unfold dirichletSobolevWeight
  exact Real.rpow_zero _

lemma sq_sqrt_dirichletSobolevWeight {g : SmoothRiemannianMetric (I_half n) M}
    (i : DirichletLaplacianEigenIndex g) (σ : ℝ) :
    Real.sqrt (dirichletSobolevWeight i σ) ^ 2 =
      dirichletSobolevWeight i σ :=
  Real.sq_sqrt (dirichletSobolevWeight_nonneg i σ)

def dirichletL2Coeff {g : SmoothRiemannianMetric (I_half n) M}
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g))
    (i : DirichletLaplacianEigenIndex g) : ℝ :=
  (dirichletLaplacianHilbertBasis g).repr u i

structure DirichletHs (g : SmoothRiemannianMetric (I_half n) M) (σ : ℝ) where
  coeff : DirichletLaplacianEigenIndex g → ℝ
  weighted_summable :
    Summable (fun i => dirichletSobolevWeight i σ *
      (coeff i) ^ 2)

namespace DirichletHs

variable {g : SmoothRiemannianMetric (I_half n) M} {σ : ℝ}

@[ext] lemma ext {S T : DirichletHs g σ}
    (h : S.coeff = T.coeff) : S = T := by
  cases S; cases T; cases h; rfl

instance : Zero (DirichletHs g σ) where
  zero := ⟨fun _ => 0, by simp⟩

@[simp] lemma zero_coeff :
    (0 : DirichletHs g σ).coeff =
      (fun _ => 0) := rfl

instance : Add (DirichletHs g σ) where
  add S T := ⟨fun i => S.coeff i + T.coeff i,
    Summable.weighted_add_sq (fun i => dirichletSobolevWeight_nonneg i σ)
      S.weighted_summable T.weighted_summable⟩

@[simp] lemma add_coeff
    (S T : DirichletHs g σ) :
    (S + T).coeff = (fun i => S.coeff i + T.coeff i) := rfl

instance : Neg (DirichletHs g σ) where
  neg S := ⟨fun i => -S.coeff i, by simpa only [neg_sq] using S.weighted_summable⟩

@[simp] lemma neg_coeff (S : DirichletHs g σ) :
    (-S).coeff = (fun i => -S.coeff i) := rfl

instance : Sub (DirichletHs g σ) where
  sub S T := ⟨fun i => S.coeff i - T.coeff i,
    Summable.weighted_sub_sq (fun i => dirichletSobolevWeight_nonneg i σ)
      S.weighted_summable T.weighted_summable⟩

@[simp] lemma sub_coeff
    (S T : DirichletHs g σ) :
    (S - T).coeff = (fun i => S.coeff i - T.coeff i) := rfl

instance : SMul ℝ (DirichletHs g σ) where
  smul c S := ⟨fun i => c * S.coeff i, Summable.weighted_const_mul_sq c S.weighted_summable⟩

@[simp] lemma smul_coeff (c : ℝ)
    (S : DirichletHs g σ) :
    (c • S).coeff = (fun i => c * S.coeff i) := rfl

instance : AddCommGroup (DirichletHs g σ) where
  add_assoc S T U := by ext i; simp [add_assoc]
  zero_add S := by ext i; simp
  add_zero S := by ext i; simp
  add_comm S T := by ext i; simp [add_comm]
  neg_add_cancel S := by ext i; simp
  sub_eq_add_neg S T := by ext i; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ (DirichletHs g σ) where
  one_smul S := by ext i; simp
  mul_smul a b S := by ext i; simp [mul_assoc]
  smul_zero c := by ext i; simp
  smul_add c S T := by ext i; simp [mul_add]
  add_smul a b S := by ext i; simp [add_mul]
  zero_smul S := by ext i; simp

lemma weightedProd_summable
    (S T : DirichletHs g σ) :
    Summable (fun i : DirichletLaplacianEigenIndex g =>
      dirichletSobolevWeight i σ *
        (S.coeff i * T.coeff i)) := by
  exact Summable.weighted_mul_of_sq (fun i => dirichletSobolevWeight_nonneg i σ)
    S.weighted_summable T.weighted_summable

def innerFun (S T : DirichletHs g σ) : ℝ :=
  ∑' i, dirichletSobolevWeight i σ *
    (S.coeff i * T.coeff i)

lemma innerFun_self (T : DirichletHs g σ) :
    innerFun T T =
      ∑' i, dirichletSobolevWeight i σ *
        (T.coeff i) ^ 2 := by
  simp only [innerFun, sq]

/-- Spectral coordinates with the Sobolev weight at order σ. -/
def coordinates : WeightedL2Coordinates (DirichletHs g σ)
    (DirichletLaplacianEigenIndex g) where
  weight i := dirichletSobolevWeight i σ
  pos i := dirichletSobolevWeight_pos i σ
  coeff := { toFun := coeff, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  injective := fun _ _ h => ext h
  summable x := x.weighted_summable

@[reducible] def innerCore :
    InnerProductSpace.Core ℝ
      (DirichletHs g σ) :=
  (coordinates (g := g) (σ := σ)).innerCore

instance instNormedAddCommGroup :
    NormedAddCommGroup (DirichletHs g σ) :=
  InnerProductSpace.Core.toNormedAddCommGroup
    (cd := innerCore (g := g) (σ := σ))

instance instInnerProductSpace :
    InnerProductSpace ℝ (DirichletHs g σ) :=
  InnerProductSpace.ofCore
    (innerCore (g := g) (σ := σ)).1

lemma inner_def (S T : DirichletHs g σ) :
    (inner ℝ S T : ℝ) =
      ∑' i, dirichletSobolevWeight i σ *
        (S.coeff i * T.coeff i) := rfl

lemma inner_self_eq (T : DirichletHs g σ) :
    (inner ℝ T T : ℝ) =
      ∑' i, dirichletSobolevWeight i σ *
        (T.coeff i) ^ 2 :=
  innerFun_self T

theorem norm_sq_eq_tsum
    (T : DirichletHs g σ) :
    ‖T‖ ^ 2 =
      ∑' i, dirichletSobolevWeight i σ *
        (T.coeff i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_self_eq]

theorem norm_eq_sqrt_tsum
    (T : DirichletHs g σ) :
    ‖T‖ =
      Real.sqrt (∑' i, dirichletSobolevWeight i σ *
        (T.coeff i) ^ 2) := by
  rw [← norm_sq_eq_tsum]
  exact (Real.sqrt_sq (norm_nonneg T)).symm

end DirichletHs

namespace DirichletHs

variable {g : SmoothRiemannianMetric (I_half n) M} {σ : ℝ}

lemma rescale_memℓp (T : DirichletHs g σ) :
    Memℓp (fun i : DirichletLaplacianEigenIndex g =>
      Real.sqrt (dirichletSobolevWeight i σ) *
        T.coeff i) 2 := by
  exact (memℓp_two_sqrt_mul_iff (fun i => dirichletSobolevWeight_nonneg i σ)).mpr T.weighted_summable

def rescaleToL2 (T : DirichletHs g σ) :
    lp (fun _ : DirichletLaplacianEigenIndex g => ℝ) 2 :=
  ⟨fun i => Real.sqrt (dirichletSobolevWeight i σ) *
      T.coeff i, rescale_memℓp T⟩

@[simp] lemma rescaleToL2_apply
    (T : DirichletHs g σ)
    (i : DirichletLaplacianEigenIndex g) :
    (rescaleToL2 T : _ → ℝ) i =
      Real.sqrt (dirichletSobolevWeight i σ) *
        T.coeff i := rfl

lemma rescaleFromL2_weighted_summable
    (f : lp (fun _ : DirichletLaplacianEigenIndex g => ℝ) 2) :
    Summable (fun i : DirichletLaplacianEigenIndex g =>
      dirichletSobolevWeight i σ *
        ((Real.sqrt (dirichletSobolevWeight i σ))⁻¹ *
          (f : _ → ℝ) i) ^ 2) := by
  exact lp.summable_weighted_inv_sqrt_mul_sq f (fun i => dirichletSobolevWeight_pos i σ)

def rescaleFromL2
    (f : lp (fun _ : DirichletLaplacianEigenIndex g => ℝ) 2) :
    DirichletHs g σ where
  coeff i := (Real.sqrt (dirichletSobolevWeight i σ))⁻¹ *
    (f : _ → ℝ) i
  weighted_summable := rescaleFromL2_weighted_summable f

@[simp] lemma rescaleFromL2_coeff
    (f : lp (fun _ : DirichletLaplacianEigenIndex g => ℝ) 2)
    (i : DirichletLaplacianEigenIndex g) :
    (rescaleFromL2 (g := g) (σ := σ) f).coeff i =
      (Real.sqrt (dirichletSobolevWeight i σ))⁻¹ *
        (f : _ → ℝ) i := rfl

def rescaleEquivL2 :
    DirichletHs g σ ≃ₗᵢ[ℝ]
      lp (fun _ : DirichletLaplacianEigenIndex g => ℝ) 2 :=
  (coordinates (g := g) (σ := σ)).rescaleEquiv
    (fun T => norm_sq_eq_tsum T)
    (rescaleFromL2) (fun _ _ => rfl)

@[simp] lemma rescaleEquivL2_apply
    (T : DirichletHs g σ) :
    (rescaleEquivL2 (g := g) (σ := σ) T : _ → ℝ) =
      (fun i => Real.sqrt (dirichletSobolevWeight i σ) *
        T.coeff i) := rfl

instance instCompleteSpace :
    CompleteSpace (DirichletHs g σ) :=
  (rescaleEquivL2
    (g := g) (σ := σ)).toIsometryEquiv.completeSpace

end DirichletHs

abbrev DirichletHk (g : SmoothRiemannianMetric (I_half n) M) (k : ℕ) : Type _ :=
  DirichletHs g (k : ℝ)

end Hs
end Sobolev
end Analysis
end DifferentialGeometry

end
