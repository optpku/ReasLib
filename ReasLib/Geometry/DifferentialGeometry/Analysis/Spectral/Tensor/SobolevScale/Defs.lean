/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.SpecialFunctions.Pow.Weighted
import ReasLib.Analysis.InnerProductSpace.WeightedL2
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def tensorSobolevWeight {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) (σ : ℝ) : ℝ :=
  (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ σ

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorSobolevWeight_natCast {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx (I := I) g r s) (k : ℕ) :
    tensorSobolevWeight i (k : ℝ) = (i.fst.val⁻¹) ^ k := by
  unfold tensorSobolevWeight
  rw [Real.rpow_natCast]
  exact congrArg (· ^ k) i.fst.one_add_laplacianEigenvalue_eq_inv_val

omit [NeZero (Module.finrank ℝ E)] in
lemma one_le_one_add_lambda {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (1 : ℝ) ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
  have h := tensor_lambda_nonneg (I := I) (M := M) i
  linarith

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorSobolevWeight_pos {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) (σ : ℝ) :
    0 < tensorSobolevWeight (I := I) (M := M) i σ := by
  unfold tensorSobolevWeight
  have h : (1 : ℝ) ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i :=
    one_le_one_add_lambda (I := I) (M := M) i
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos h) σ

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorSobolevWeight_nonneg {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) (σ : ℝ) :
    0 ≤ tensorSobolevWeight (I := I) (M := M) i σ :=
  (tensorSobolevWeight_pos (I := I) (M := M) i σ).le

omit [NeZero (Module.finrank ℝ E)] in
lemma one_le_tensorSobolevWeight {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) {σ : ℝ} (hσ : 0 ≤ σ) :
    1 ≤ tensorSobolevWeight (I := I) (M := M) i σ := by
  unfold tensorSobolevWeight
  exact Real.one_le_rpow (one_le_one_add_lambda (I := I) (M := M) i) hσ

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorSobolevWeight_zero {g : SmoothRiemannianMetric I M}
    {r s : ℕ} (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i (0 : ℝ) = 1 := by
  unfold tensorSobolevWeight
  exact Real.rpow_zero _

omit [NeZero (Module.finrank ℝ E)] in
lemma sq_sqrt_tensorSobolevWeight {g : SmoothRiemannianMetric I M}
    {r s : ℕ} (i : TensorEigenIdx (I := I) (M := M) g r s) (σ : ℝ) :
    Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i σ :=
  Real.sq_sqrt (tensorSobolevWeight_nonneg (I := I) (M := M) i σ)

namespace TensorHs

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorSobolevWeight_add (i : TensorEigenIdx (I := I) (M := M) g r s)
    (σ τ : ℝ) :
    tensorSobolevWeight (I := I) (M := M) i (σ + τ) =
      tensorSobolevWeight (I := I) (M := M) i σ *
        tensorSobolevWeight (I := I) (M := M) i τ := by
  unfold tensorSobolevWeight
  exact Real.rpow_add
    (lt_of_lt_of_le one_pos (one_le_one_add_lambda (I := I) (M := M) i)) σ τ

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorSobolevWeight_neg (i : TensorEigenIdx (I := I) (M := M) g r s)
    (σ : ℝ) :
    tensorSobolevWeight (I := I) (M := M) i (-σ) =
      (tensorSobolevWeight (I := I) (M := M) i σ)⁻¹ := by
  unfold tensorSobolevWeight
  exact Real.rpow_neg
    (le_trans zero_le_one (one_le_one_add_lambda (I := I) (M := M) i)) σ

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorSobolevWeight_sub (i : TensorEigenIdx (I := I) (M := M) g r s)
    (σ τ : ℝ) :
    tensorSobolevWeight (I := I) (M := M) i (σ - τ) =
      tensorSobolevWeight (I := I) (M := M) i σ *
        (tensorSobolevWeight (I := I) (M := M) i τ)⁻¹ := by
  rw [sub_eq_add_neg, tensorSobolevWeight_add (I := I) (M := M),
    tensorSobolevWeight_neg (I := I) (M := M)]

omit [NeZero (Module.finrank ℝ E)] in
lemma fractionalPower_weight_term (i : TensorEigenIdx (I := I) (M := M) g r s)
    (θ σ : ℝ) (c : ℝ) :
    tensorSobolevWeight (I := I) (M := M) i (σ - 2 * θ) *
        (tensorSobolevWeight (I := I) (M := M) i θ * c) ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i σ * c ^ 2 := by
  rw [mul_pow, ← mul_assoc, sq (tensorSobolevWeight i θ), ← tensorSobolevWeight_add,
    ← tensorSobolevWeight_add, show σ - 2 * θ + (θ + θ) = σ by ring]

end TensorHs

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorSobolevWeight_eq_sqrt_mul_sqrt {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx g r s) {σ τ ρ : ℝ} (h : σ + τ = 2 * ρ) :
    tensorSobolevWeight i ρ =
      Real.sqrt (tensorSobolevWeight i σ) * Real.sqrt (tensorSobolevWeight i τ) :=
  Real.rpow_eq_sqrt_mul_sqrt (lt_of_lt_of_le one_pos (one_le_one_add_lambda i)) h

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorSobolevWeight_half_natCast {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx (I := I) g r s) (k : ℕ) :
    tensorSobolevWeight i ((k : ℝ) / 2) = i.fst.frequency ^ k := by
  apply (sq_eq_sq₀ (tensorSobolevWeight_nonneg i _)
    (pow_nonneg (zero_le_one.trans i.fst.one_le_frequency) _)).mp
  rw [sq, ← TensorHs.tensorSobolevWeight_add, add_halves, tensorSobolevWeight_natCast,
    ← pow_mul, Nat.mul_comm k 2, i.fst.frequency_even_pow]

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorSobolevWeight_add_two {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx g r s) (a : ℝ) :
    tensorSobolevWeight i (a + 2) = tensorSobolevWeight i a * (1 + i.lambda) ^ 2 := by
  rw [TensorHs.tensorSobolevWeight_add]
  simp only [tensorSobolevWeight, Real.rpow_two]

def tensorL2Coeff {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (T : TensorL2 r s g) (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ℝ :=
  (tensorResolventHilbertEigenbasisSigma
    (I := I) (M := M) h_compact).repr T i

omit [NeZero (Module.finrank ℝ E)] in
/-- Equality in the tensor completion is detected by the resolvent coefficients. -/
theorem tensorL2_ext_of_tensorL2Coeff
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator
      (tensorResolventL2 (I := I) (M := M) g r s))
    {S T : TensorL2 r s g}
    (h : ∀ i, tensorL2Coeff (I := I) (M := M) h_compact S i =
      tensorL2Coeff (I := I) (M := M) h_compact T i) :
    S = T := by
  apply (tensorResolventHilbertEigenbasisSigma (I := I) (M := M) h_compact).repr.injective
  ext i
  exact h i

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorL2Coeff_eq_inner {g : SmoothRiemannianMetric I M}
    {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (T : TensorL2 r s g) (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorL2Coeff (I := I) (M := M) h_compact T i =
      ⟪tensorResolventHilbertEigenbasisSigma
        (I := I) (M := M) h_compact i, T⟫_ℝ := by
  unfold tensorL2Coeff
  exact HilbertBasis.repr_apply_apply _ T i

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorL2Coeff_summable_sq {g : SmoothRiemannianMetric I M}
    {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (T : TensorL2 r s g) :
    Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      (tensorL2Coeff (I := I) (M := M) h_compact T i) ^ 2) := by
  have h := tensorSummable_basis_coeff_sq
    (I := I) (M := M) h_compact T
  have h_eq : (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
        ‖⟪tensorResolventHilbertEigenbasisSigma
            (I := I) (M := M) h_compact i, T⟫_ℝ‖ ^ 2) =
      (fun i => (tensorL2Coeff (I := I) (M := M) h_compact T i) ^ 2)
      := by
    funext i
    rw [tensorL2Coeff_eq_inner, Real.norm_eq_abs, sq_abs]
  rwa [h_eq] at h

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorL2Coeff_add {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (S T : TensorL2 r s g) (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorL2Coeff (I := I) (M := M) h_compact (S + T) i =
      tensorL2Coeff (I := I) (M := M) h_compact S i +
        tensorL2Coeff (I := I) (M := M) h_compact T i := by
  unfold tensorL2Coeff
  rw [map_add]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorL2Coeff_smul {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (c : ℝ) (T : TensorL2 r s g)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorL2Coeff (I := I) (M := M) h_compact (c • T) i =
      c * tensorL2Coeff (I := I) (M := M) h_compact T i := by
  unfold tensorL2Coeff
  rw [map_smul]
  rfl

structure TensorHs (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ) where
  coeff : TensorEigenIdx (I := I) (M := M) g r s → ℝ
  weighted_summable :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
      (coeff i) ^ 2)

def tensorHsOfSpectralMassMajorant {g : SmoothRiemannianMetric I M}
    {r s : ℕ} {σ : ℝ}
    (c : TensorEigenIdx (I := I) (M := M) g r s → ℝ)
    (B : TensorEigenIdx (I := I) (M := M) g r s → ℝ) (hB : Summable B)
    (hle : ∀ i, tensorSobolevWeight (I := I) (M := M) i σ * (c i) ^ 2 ≤ B i) :
    TensorHs (I := I) (M := M) g r s σ where
  coeff := c
  weighted_summable :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg
        (tensorSobolevWeight_nonneg (I := I) (M := M) i σ) (sq_nonneg _))
      hle hB

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorHs_of_spectralMass_majorant_coeff
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}
    (c : TensorEigenIdx (I := I) (M := M) g r s → ℝ)
    (B : TensorEigenIdx (I := I) (M := M) g r s → ℝ) (hB : Summable B)
    (hle : ∀ i, tensorSobolevWeight (I := I) (M := M) i σ * (c i) ^ 2 ≤ B i) :
    (tensorHsOfSpectralMassMajorant (I := I) (M := M) c B hB hle).coeff = c :=
  rfl

namespace TensorHs

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}

omit [NeZero (Module.finrank ℝ E)] in
@[ext] lemma ext {S T : TensorHs (I := I) (M := M) g r s σ}
    (h : S.coeff = T.coeff) : S = T := by
  cases S; cases T; cases h; rfl

instance : Zero (TensorHs (I := I) (M := M) g r s σ) where
  zero := ⟨fun _ => 0, by simp⟩

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma zero_coeff :
    (0 : TensorHs (I := I) (M := M) g r s σ).coeff =
      (fun _ => 0) := rfl

instance : Add (TensorHs (I := I) (M := M) g r s σ) where
  add S T := ⟨fun i => S.coeff i + T.coeff i,
    Summable.weighted_add_sq (fun i => tensorSobolevWeight_nonneg (I := I) (M := M) i σ)
      S.weighted_summable T.weighted_summable⟩

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma add_coeff
    (S T : TensorHs (I := I) (M := M) g r s σ) :
    (S + T).coeff = (fun i => S.coeff i + T.coeff i) := rfl

instance : Neg (TensorHs (I := I) (M := M) g r s σ) where
  neg S := ⟨fun i => -S.coeff i, by simpa only [neg_sq] using S.weighted_summable⟩

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma neg_coeff (S : TensorHs (I := I) (M := M) g r s σ) :
    (-S).coeff = (fun i => -S.coeff i) := rfl

instance : SMul ℝ (TensorHs (I := I) (M := M) g r s σ) where
  smul c S := ⟨fun i => c * S.coeff i, Summable.weighted_const_mul_sq c S.weighted_summable⟩

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma smul_coeff (c : ℝ)
    (S : TensorHs (I := I) (M := M) g r s σ) :
    (c • S).coeff = (fun i => c * S.coeff i) := rfl

instance : AddCommGroup (TensorHs (I := I) (M := M) g r s σ) where
  add_assoc S T U := by ext i; simp [add_assoc]
  zero_add S := by ext i; simp
  add_zero S := by ext i; simp
  add_comm S T := by ext i; simp [add_comm]
  neg_add_cancel S := by ext i; simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ (TensorHs (I := I) (M := M) g r s σ) where
  one_smul S := by ext i; simp
  mul_smul a b S := by ext i; simp [mul_assoc]
  smul_zero c := by ext i; simp
  smul_add c S T := by ext i; simp [mul_add]
  add_smul a b S := by ext i; simp [add_mul]
  zero_smul S := by ext i; simp

omit [NeZero (Module.finrank ℝ E)] in
lemma weightedProd_summable
    (S T : TensorHs (I := I) (M := M) g r s σ) :
    Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      tensorSobolevWeight (I := I) (M := M) i σ *
        (S.coeff i * T.coeff i)) := by
  exact Summable.weighted_mul_of_sq (fun i => tensorSobolevWeight_nonneg (I := I) (M := M) i σ)
    S.weighted_summable T.weighted_summable

def innerFun (S T : TensorHs (I := I) (M := M) g r s σ) : ℝ :=
  ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
    (S.coeff i * T.coeff i)

omit [NeZero (Module.finrank ℝ E)] in
lemma innerFun_self (T : TensorHs (I := I) (M := M) g r s σ) :
    innerFun (I := I) (M := M) T T =
      ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
        (T.coeff i) ^ 2 := by
  simp only [innerFun, sq]

/-- Spectral coordinates with the Sobolev weight at order σ. -/
def coordinates : WeightedL2Coordinates (TensorHs (I := I) (M := M) g r s σ)
    (TensorEigenIdx (I := I) (M := M) g r s) where
  weight i := tensorSobolevWeight (I := I) (M := M) i σ
  pos i := tensorSobolevWeight_pos (I := I) (M := M) i σ
  coeff := { toFun := coeff, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  injective := fun _ _ h => ext h
  summable x := x.weighted_summable

@[reducible] def innerCore :
    InnerProductSpace.Core ℝ
      (TensorHs (I := I) (M := M) g r s σ) :=
  (coordinates (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ)).innerCore

instance instNormedAddCommGroup :
    NormedAddCommGroup (TensorHs (I := I) (M := M) g r s σ) :=
  InnerProductSpace.Core.toNormedAddCommGroup
    (cd := innerCore (I := I) (M := M) (g := g) (r := r) (s := s)
      (σ := σ))

instance instInnerProductSpace :
    InnerProductSpace ℝ (TensorHs (I := I) (M := M) g r s σ) :=
  InnerProductSpace.ofCore
    (innerCore (I := I) (M := M) (g := g) (r := r) (s := s)
      (σ := σ)).1

omit [NeZero (Module.finrank ℝ E)] in
lemma inner_def (S T : TensorHs (I := I) (M := M) g r s σ) :
    (inner ℝ S T : ℝ) =
      ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
        (S.coeff i * T.coeff i) := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma inner_self_eq (T : TensorHs (I := I) (M := M) g r s σ) :
    (inner ℝ T T : ℝ) =
      ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
        (T.coeff i) ^ 2 :=
  innerFun_self (I := I) (M := M) T

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_sq_eq_tsum
    (T : TensorHs (I := I) (M := M) g r s σ) :
    ‖T‖ ^ 2 =
      ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
        (T.coeff i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_self_eq]

omit [NeZero (Module.finrank ℝ E)] in
lemma weight_mul_coeff_sq_le_normSq
    (T : TensorHs (I := I) (M := M) g r s σ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i σ * (T.coeff i) ^ 2 ≤ ‖T‖ ^ 2 := by
  exact (coordinates (I := I) (g := g) (r := r) (s := s) (σ := σ)).weighted_sq_le_norm_sq
    norm_sq_eq_tsum T i

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_eq_sqrt_tsum
    (T : TensorHs (I := I) (M := M) g r s σ) :
    ‖T‖ =
      Real.sqrt (∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
        (T.coeff i) ^ 2) := by
  rw [← norm_sq_eq_tsum]
  exact (Real.sqrt_sq (norm_nonneg T)).symm

omit [NeZero (Module.finrank ℝ E)] in
/-- A summable negative power gives absolute convergence of the coefficients
at half the remaining Sobolev order, with an explicit norm estimate. -/
theorem weighted_abs_summable_and_le {p t : ℝ}
    (hs : Summable (fun i : TensorEigenIdx (I := I) g r s => tensorSobolevWeight i (-p)))
    (hσ : σ = 2 * t + p) (T : TensorHs g r s σ) :
    Summable (fun i => |T.coeff i| * tensorSobolevWeight i t) ∧
      ∑' i, |T.coeff i| * tensorSobolevWeight i t ≤
        Real.sqrt (∑' i : TensorEigenIdx (I := I) g r s, tensorSobolevWeight i (-p)) * ‖T‖ := by
  exact (coordinates (I := I) (g := g) (r := r) (s := s) (σ := σ)).weighted_abs_summable_and_le
    norm_sq_eq_tsum (fun i => tensorSobolevWeight_nonneg i _) hs
    (fun i => tensorSobolevWeight_eq_sqrt_mul_sqrt i (show σ + -p = 2 * t by rw [hσ]; ring)) T

end TensorHs

namespace TensorHs

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}

omit [NeZero (Module.finrank ℝ E)] in
lemma rescale_memℓp (T : TensorHs (I := I) (M := M) g r s σ) :
    Memℓp (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) *
        T.coeff i) 2 := by
  exact (memℓp_two_sqrt_mul_iff (fun i => tensorSobolevWeight_nonneg (I := I) (M := M) i σ)).mpr T.weighted_summable

def rescaleToL2 (T : TensorHs (I := I) (M := M) g r s σ) :
    lp (fun _ : TensorEigenIdx (I := I) (M := M) g r s => ℝ) 2 :=
  ⟨fun i => Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) *
      T.coeff i, rescale_memℓp (I := I) (M := M) T⟩

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma rescaleToL2_apply
    (T : TensorHs (I := I) (M := M) g r s σ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (rescaleToL2 (I := I) (M := M) T : _ → ℝ) i =
      Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) *
        T.coeff i := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma rescaleFromL2_weighted_summable
    (f : lp (fun _ : TensorEigenIdx (I := I) (M := M) g r s => ℝ) 2) :
    Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      tensorSobolevWeight (I := I) (M := M) i σ *
        ((Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ *
          (f : _ → ℝ) i) ^ 2) := by
  exact lp.summable_weighted_inv_sqrt_mul_sq f (fun i => tensorSobolevWeight_pos (I := I) (M := M) i σ)

def rescaleFromL2
    (f : lp (fun _ : TensorEigenIdx (I := I) (M := M) g r s => ℝ) 2) :
    TensorHs (I := I) (M := M) g r s σ where
  coeff i := (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ *
    (f : _ → ℝ) i
  weighted_summable := rescaleFromL2_weighted_summable (I := I) (M := M) f

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma rescaleFromL2_coeff
    (f : lp (fun _ : TensorEigenIdx (I := I) (M := M) g r s => ℝ) 2)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (rescaleFromL2 (I := I) (M := M) (σ := σ)
        f).coeff i =
      (Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ *
        (f : _ → ℝ) i := rfl

def rescaleEquivL2 :
    TensorHs (I := I) (M := M) g r s σ ≃ₗᵢ[ℝ]
      lp (fun _ : TensorEigenIdx (I := I) (M := M) g r s => ℝ) 2 :=
  (coordinates (I := I) (M := M) (g := g) (r := r) (s := s) (σ := σ)).rescaleEquiv
    (fun T => norm_sq_eq_tsum (I := I) (M := M) T)
    (rescaleFromL2 (I := I) (M := M)) (fun _ _ => rfl)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma rescaleEquivL2_apply
    (T : TensorHs (I := I) (M := M) g r s σ) :
    (rescaleEquivL2 (I := I) (M := M)
      (σ := σ) T : _ → ℝ) =
      (fun i => Real.sqrt (tensorSobolevWeight (I := I) (M := M) i σ) *
        T.coeff i) := rfl

instance instCompleteSpace :
    CompleteSpace (TensorHs (I := I) (M := M) g r s σ) :=
  (rescaleEquivL2 (I := I) (M := M)
    (g := g) (r := r) (s := s)
    (σ := σ)).toIsometryEquiv.completeSpace

end TensorHs

namespace TensorHs

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}

omit [NeZero (Module.finrank ℝ E)] in
lemma coeff_summable_sq_of_nonneg (hσ : 0 ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      (T.coeff i) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) ?_
    T.weighted_summable
  intro i
  have hw : 1 ≤ tensorSobolevWeight (I := I) (M := M) i σ :=
    one_le_tensorSobolevWeight (I := I) (M := M) i hσ
  have hsq : 0 ≤ (T.coeff i) ^ 2 := sq_nonneg _
  nlinarith [hw, hsq]

def toL2Seq (hσ : 0 ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    lp (fun _ : TensorEigenIdx (I := I) (M := M) g r s => ℝ) 2 :=
  ⟨T.coeff, by
    apply memℓp_gen
    have hpr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h_eq :
        (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
          ‖T.coeff i‖ ^ (2 : ℝ≥0∞).toReal) =
        (fun i => (T.coeff i) ^ 2) := by
      funext i
      rw [hpr, Real.norm_eq_abs, ← sq_abs]
      norm_num
    rw [h_eq]
    exact coeff_summable_sq_of_nonneg (I := I) (M := M) hσ T⟩

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma toL2Seq_apply (hσ : 0 ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (toL2Seq (I := I) (M := M) hσ T : _ → ℝ) i = T.coeff i := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma toL2Seq_add (hσ : 0 ≤ σ)
    (S T : TensorHs (I := I) (M := M) g r s σ) :
    toL2Seq (I := I) (M := M) hσ (S + T) =
      toL2Seq (I := I) (M := M) hσ S + toL2Seq (I := I) (M := M) hσ T := by
  apply lp.ext
  funext i
  simp only [toL2Seq_apply, lp.coeFn_add, Pi.add_apply, add_coeff]

omit [NeZero (Module.finrank ℝ E)] in
lemma toL2Seq_smul (hσ : 0 ≤ σ) (c : ℝ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    toL2Seq (I := I) (M := M) hσ (c • T) =
      c • toL2Seq (I := I) (M := M) hσ T := by
  apply lp.ext
  funext i
  simp only [toL2Seq_apply, lp.coeFn_smul, Pi.smul_apply, smul_coeff,
    smul_eq_mul]

def toL2FunOfCompact
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hσ : 0 ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    TensorL2 r s g :=
  (tensorResolventHilbertEigenbasisSigma
    (I := I) (M := M) h_compact).repr.symm
    (toL2Seq (I := I) (M := M) hσ T)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorL2Coeff_ofCompact_toL2Fun_ofCompact
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hσ : 0 ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorL2Coeff (I := I) (M := M) h_compact
        (toL2FunOfCompact (I := I) (M := M) h_compact hσ T) i = T.coeff i := by
  unfold tensorL2Coeff toL2FunOfCompact
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma toL2Fun_ofCompact_add
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hσ : 0 ≤ σ)
    (S T : TensorHs (I := I) (M := M) g r s σ) :
    toL2FunOfCompact (I := I) (M := M) h_compact hσ (S + T) =
      toL2FunOfCompact (I := I) (M := M) h_compact hσ S +
        toL2FunOfCompact (I := I) (M := M) h_compact hσ T := by
  unfold toL2FunOfCompact
  rw [toL2Seq_add (I := I) (M := M) hσ S T, map_add]

omit [NeZero (Module.finrank ℝ E)] in
lemma toL2Fun_ofCompact_smul
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hσ : 0 ≤ σ) (c : ℝ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    toL2FunOfCompact (I := I) (M := M) h_compact hσ (c • T) =
      c • toL2FunOfCompact (I := I) (M := M) h_compact hσ T := by
  unfold toL2FunOfCompact
  rw [toL2Seq_smul (I := I) (M := M) hσ c T, map_smul]

omit [NeZero (Module.finrank ℝ E)] in
lemma norm_toL2Fun_ofCompact_le
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hσ : 0 ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    ‖toL2FunOfCompact (I := I) (M := M) h_compact hσ T‖ ≤ ‖T‖ := by
  have h_l2_sq : ‖toL2FunOfCompact (I := I) (M := M) h_compact hσ T‖ ^ 2 =
      ∑' i, (T.coeff i) ^ 2 := by
    have h_par := tensorParseval_norm_sq (I := I) (M := M) h_compact
      (toL2FunOfCompact (I := I) (M := M) h_compact hσ T)
    have h_eq :
        (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
          ‖⟪tensorResolventHilbertEigenbasisSigma
              (I := I) (M := M) h_compact i,
            toL2FunOfCompact (I := I) (M := M) h_compact hσ T⟫_ℝ‖ ^ 2) =
        (fun i => (T.coeff i) ^ 2) := by
      funext i
      rw [← tensorL2Coeff_eq_inner,
        tensorL2Coeff_ofCompact_toL2Fun_ofCompact,
        Real.norm_eq_abs, sq_abs]
    rwa [h_eq] at h_par
  have h_hs_sq : ‖T‖ ^ 2 =
      ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
        (T.coeff i) ^ 2 :=
    norm_sq_eq_tsum (I := I) (M := M) T
  have h_summ_unweighted :
      Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
        (T.coeff i) ^ 2) :=
    coeff_summable_sq_of_nonneg (I := I) (M := M) hσ T
  have h_le_terms : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      (T.coeff i) ^ 2 ≤
        tensorSobolevWeight (I := I) (M := M) i σ * (T.coeff i) ^ 2 := by
    intro i
    have hw : 1 ≤ tensorSobolevWeight (I := I) (M := M) i σ :=
      one_le_tensorSobolevWeight (I := I) (M := M) i hσ
    nlinarith [hw, sq_nonneg (T.coeff i)]
  have h_tsum_le :
      ∑' i, (T.coeff i) ^ 2 ≤
        ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
          (T.coeff i) ^ 2 :=
    Summable.tsum_le_tsum h_le_terms h_summ_unweighted T.weighted_summable
  have h_sq_le :
      ‖toL2FunOfCompact (I := I) (M := M) h_compact hσ T‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    rw [h_l2_sq, h_hs_sq]; exact h_tsum_le
  have h1 : 0 ≤ ‖toL2FunOfCompact (I := I) (M := M) h_compact hσ T‖ :=
    norm_nonneg _
  have h2 : 0 ≤ ‖T‖ := norm_nonneg T
  nlinarith [h_sq_le, h1, h2]

end TensorHs

def tensorHsToL2 {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) {σ : ℝ}
    (hσ : 0 ≤ σ) :
    TensorHs (I := I) (M := M) g r s σ →L[ℝ]
      TensorL2 r s g :=
  LinearMap.mkContinuous
    { toFun := TensorHs.toL2FunOfCompact (I := I) (M := M) h_compact hσ
      map_add' := TensorHs.toL2Fun_ofCompact_add (I := I) (M := M) h_compact hσ
      map_smul' := fun c T =>
        TensorHs.toL2Fun_ofCompact_smul (I := I) (M := M) h_compact hσ c T }
    1
    (fun T => by
      change ‖TensorHs.toL2FunOfCompact (I := I) (M := M) h_compact hσ T‖
          ≤ 1 * ‖T‖
      rw [one_mul]
      exact TensorHs.norm_toL2Fun_ofCompact_le (I := I) (M := M) h_compact hσ T)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorHsToL2_apply {g : SmoothRiemannianMetric I M}
    {r s : ℕ}
    {h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)} {σ : ℝ}
    (hσ : 0 ≤ σ) (T : TensorHs (I := I) (M := M) g r s σ) :
    tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
        h_compact hσ T =
      TensorHs.toL2FunOfCompact (I := I) (M := M) h_compact hσ T := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsToL2_opNorm_le_one {g : SmoothRiemannianMetric I M}
    {r s : ℕ}
    {h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)} {σ : ℝ}
    (hσ : 0 ≤ σ) :
    ‖tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
        h_compact hσ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsToL2_tensorL2Coeff
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)} {σ : ℝ}
    (hσ : 0 ≤ σ) (T : TensorHs (I := I) (M := M) g r s σ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorL2Coeff (I := I) (M := M) h_compact
        (tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
          h_compact hσ T) i = T.coeff i := by
  rw [tensorHsToL2_apply]
  exact TensorHs.tensorL2Coeff_ofCompact_toL2Fun_ofCompact
    (I := I) (M := M) h_compact hσ T i

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsToL2_injective {g : SmoothRiemannianMetric I M}
    {r s : ℕ}
    {h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)} {σ : ℝ}
    (hσ : 0 ≤ σ) :
    Function.Injective
      (tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
        h_compact hσ) := by
  intro S T hST
  ext i
  have hS := tensorHsToL2_tensorL2Coeff
    (I := I) (M := M) (h_compact := h_compact) hσ S i
  have hT := tensorHsToL2_tensorL2Coeff
    (I := I) (M := M) (h_compact := h_compact) hσ T i
  rw [← hS, ← hT, hST]

def tensorHsZeroEquivL2 {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) :
    TensorHs (I := I) (M := M) g r s 0 ≃ₗᵢ[ℝ]
      TensorL2 r s g :=
  (TensorHs.rescaleEquivL2 (I := I) (M := M)
    (g := g) (r := r) (s := s) (σ := 0)).trans
    (tensorResolventHilbertEigenbasisSigma
      (I := I) (M := M) h_compact).repr.symm

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsZeroEquivL2_tensorL2Coeff
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (T : TensorHs (I := I) (M := M) g r s 0)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorL2Coeff (I := I) (M := M) h_compact
        (tensorHsZeroEquivL2 (I := I) (M := M) h_compact T) i =
      T.coeff i := by
  unfold tensorHsZeroEquivL2 tensorL2Coeff
  rw [LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  change (TensorHs.rescaleEquivL2 (I := I) (M := M) T : _ → ℝ) i = T.coeff i
  rw [TensorHs.rescaleEquivL2_apply]
  simp only [tensorSobolevWeight_zero, Real.sqrt_one, one_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsZeroEquivL2_symm_coeff
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (U : TensorL2 r s g)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ((tensorHsZeroEquivL2 (I := I) (M := M) h_compact).symm U).coeff i =
      tensorL2Coeff (I := I) (M := M) h_compact U i := by
  have h := tensorHsZeroEquivL2_tensorL2Coeff
    (I := I) (M := M) h_compact
    ((tensorHsZeroEquivL2 (I := I) (M := M) h_compact).symm U) i
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

def tensorHsOfFiniteSupport {g : SmoothRiemannianMetric I M} {r s : ℕ} (σ : ℝ)
    (f : TensorEigenIdx (I := I) (M := M) g r s → ℝ)
    (hf : (Function.support f).Finite) :
    TensorHs (I := I) (M := M) g r s σ where
  coeff := f
  weighted_summable := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset hf
    intro i hi
    simp only [Function.mem_support] at hi ⊢
    intro hfi
    apply hi
    rw [hfi]
    ring

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorHsOfFiniteSupport_coeff {g : SmoothRiemannianMetric I M}
    {r s : ℕ} (σ : ℝ)
    (f : TensorEigenIdx (I := I) (M := M) g r s → ℝ)
    (hf : (Function.support f).Finite) :
    (tensorHsOfFiniteSupport (I := I) (M := M) σ f hf).coeff =
      f := rfl

open scoped Classical in
def tensorHsBasisVec {g : SmoothRiemannianMetric I M} {r s : ℕ} (σ : ℝ)
    (j : TensorEigenIdx (I := I) (M := M) g r s) :
    TensorHs (I := I) (M := M) g r s σ :=
  tensorHsOfFiniteSupport (I := I) (M := M) σ
    (fun i => if i = j then (1 : ℝ) else 0)
    (by
      apply Set.Finite.subset (Set.finite_singleton j)
      intro i hi
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not] at hi
      simpa using hi)

open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorHsBasisVec_coeff {g : SmoothRiemannianMetric I M}
    {r s : ℕ} (σ : ℝ)
    (j i : TensorEigenIdx (I := I) (M := M) g r s) :
    (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ j).coeff i =
      (if i = j then (1 : ℝ) else 0) := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsToL2_tensorHsBasisVec {g : SmoothRiemannianMetric I M}
    {r s : ℕ}
    {h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)} {σ : ℝ}
    (hσ : 0 ≤ σ) (j : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
        h_compact hσ
        (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ j) =
      tensorResolventHilbertEigenbasisSigma
        (I := I) (M := M) h_compact j := by
  classical
  set b := tensorResolventHilbertEigenbasisSigma
    (I := I) (M := M) h_compact with hb
  apply b.repr.injective
  ext i
  have h_lhs : (b.repr (tensorHsToL2
        (I := I) (M := M) (g := g) (r := r) (s := s) h_compact hσ
        (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ j))) i =
      (if i = j then (1 : ℝ) else 0) := by
    have h_coeff : tensorL2Coeff (I := I) (M := M) h_compact
        (tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
          h_compact hσ
          (tensorHsBasisVec (I := I) (M := M) (g := g) (r := r) (s := s) σ j)) i =
        (if i = j then (1 : ℝ) else 0) := by
      rw [tensorHsToL2_tensorL2Coeff, tensorHsBasisVec_coeff]
    rw [← h_coeff]
    rfl
  have h_rhs : (b.repr (b j)) i = (if i = j then (1 : ℝ) else 0) := by
    rw [b.repr_self, lp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [h_lhs, h_rhs]

end TensorHeatEquation
end Parabolic
end Analysis
end DifferentialGeometry

end
