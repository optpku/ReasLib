/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.Defs
import ReasLib.Analysis.InnerProductSpace.CompactSpectrum
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def TensorNonzeroResolventEigenvalue
    (g : SmoothRiemannianMetric I M) (r s : ℕ) : Type _ :=
  Module.End.Eigenvalues (tensorResolventL2 g r s).toLinearMap

namespace TensorNonzeroResolventEigenvalue

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

def val (μ : TensorNonzeroResolventEigenvalue g r s) : ℝ :=
  μ.1

omit [NeZero (Module.finrank ℝ E)] in
lemma eigenspace_ne_bot
    (μ : TensorNonzeroResolventEigenvalue g r s) :
    tensorResolventEigenspace g r s μ.val ≠ ⊥ :=
  μ.2

omit [NeZero (Module.finrank ℝ E)] in
lemma hasEigenvalue
    (μ : TensorNonzeroResolventEigenvalue g r s) :
    Module.End.HasEigenvalue
      ((tensorResolventL2 g r s).toLinearMap) μ.val := by
  exact μ.2

omit [NeZero (Module.finrank ℝ E)] in
lemma mem_unit_interval (μ : TensorNonzeroResolventEigenvalue (I := I) g r s) :
    μ.val ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨u, hu, hne⟩ := μ.hasEigenvalue.exists_hasEigenvector
  exact tensorResolvent_eigenvalue_mem_unit_interval (I := I) g r s hu hne

omit [NeZero (Module.finrank ℝ E)] in
lemma val_pos (μ : TensorNonzeroResolventEigenvalue (I := I) g r s) :
    0 < μ.val := μ.mem_unit_interval.1

omit [NeZero (Module.finrank ℝ E)] in
lemma val_ne_zero
    (μ : TensorNonzeroResolventEigenvalue g r s) :
    μ.val ≠ 0 := μ.val_pos.ne'

omit [NeZero (Module.finrank ℝ E)] in
lemma one_le_inv_val (μ : TensorNonzeroResolventEigenvalue (I := I) g r s) :
    1 ≤ μ.val⁻¹ := (one_le_inv₀ μ.val_pos).mpr μ.mem_unit_interval.2

/-- Each derivative of a mode costs one factor of frequency. -/
def frequency (μ : TensorNonzeroResolventEigenvalue (I := I) g r s) : ℝ :=
  Real.sqrt μ.val⁻¹

omit [NeZero (Module.finrank ℝ E)] in
lemma frequency_sq (μ : TensorNonzeroResolventEigenvalue (I := I) g r s) :
    μ.frequency ^ 2 = μ.val⁻¹ :=
  Real.sq_sqrt (inv_pos.mpr μ.val_pos).le

omit [NeZero (Module.finrank ℝ E)] in
lemma one_le_frequency (μ : TensorNonzeroResolventEigenvalue (I := I) g r s) :
    1 ≤ μ.frequency := by
  unfold frequency
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt μ.one_le_inv_val

omit [NeZero (Module.finrank ℝ E)] in
lemma frequency_even_pow (μ : TensorNonzeroResolventEigenvalue (I := I) g r s) (k : ℕ) :
    μ.frequency ^ (2 * k) = (μ.val⁻¹) ^ k := by
  rw [pow_mul, frequency_sq]

omit [NeZero (Module.finrank ℝ E)] in
lemma one_add_laplacianEigenvalue_eq_inv_val
    (μ : TensorNonzeroResolventEigenvalue (I := I) g r s) :
    1 + DifferentialGeometry.Analysis.Laplacian.laplacianEigenvalueOf μ.val = μ.val⁻¹ := by
  unfold DifferentialGeometry.Analysis.Laplacian.laplacianEigenvalueOf
  have := μ.val_ne_zero
  field_simp
  ring

omit [NeZero (Module.finrank ℝ E)] in
@[ext] lemma ext
    (μ ν : TensorNonzeroResolventEigenvalue g r s)
    (h : μ.val = ν.val) : μ = ν := Subtype.ext h

end TensorNonzeroResolventEigenvalue

/-- Index of an orthonormal eigenvector, recording the multiplicity within
the eigenspace as well as the nonzero eigenvalue of the resolvent. -/
abbrev TensorEigenIdx
    (g : SmoothRiemannianMetric I M) (r s : ℕ) : Type _ :=
  Σ μ : TensorNonzeroResolventEigenvalue g r s,
    Fin (Module.finrank ℝ
      (tensorResolventEigenspace g r s μ.val))

/-- The Laplace eigenvalue of a tensor eigenmode, obtained from its resolvent eigenvalue. -/
noncomputable abbrev TensorEigenIdx.lambda
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) : ℝ :=
  DifferentialGeometry.Analysis.Laplacian.laplacianEigenvalueOf i.fst.val

omit [NeZero (Module.finrank ℝ E)] in
theorem TensorNonzeroResolventEigenvalue.countable_ofCompact
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 g r s)) :
    Countable (TensorNonzeroResolventEigenvalue g r s) := by
  exact (h_compact.countable_eigenvalues_of_injective
    (tensorResolventL2_isPositive g r s).isSymmetric (tensorResolventL2_injective g r s)).to_subtype

noncomputable def tensorResolventEigenbasisVec
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2 g r s))
    (i : TensorEigenIdx g r s) :
    TensorL2 r s g :=
  h_compact.eigenbasisVector (tensorResolventL2_injective g r s) i

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventEigenbasisVec_mem
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2 g r s))
    (i : TensorEigenIdx g r s) :
    tensorResolventEigenbasisVec h_compact i ∈
      tensorResolventEigenspace g r s i.1.val := by
  exact h_compact.eigenbasisVector_mem (tensorResolventL2_injective g r s) i

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventEigenbasisVec_orthonormal
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2 g r s)) :
    Orthonormal ℝ
      (tensorResolventEigenbasisVec (g := g)
        (r := r) (s := s) h_compact) := by
  exact h_compact.eigenbasisVector_orthonormal
    (tensorResolventL2_isPositive g r s).isSymmetric (tensorResolventL2_injective g r s)

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventL2_apply_eigenbasisVec
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (hc : IsCompactOperator (tensorResolventL2 g r s))
    (i : TensorEigenIdx (I := I) g r s) :
    tensorResolventL2 g r s (tensorResolventEigenbasisVec hc i) =
      i.1.val • tensorResolventEigenbasisVec hc i :=
  (mem_tensorResolventEigenspace_iff g r s i.1.val _).mp (tensorResolventEigenbasisVec_mem hc i)

noncomputable def tensorResolventHilbertEigenbasisSigma
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2 g r s)) :
    HilbertBasis
      (TensorEigenIdx g r s)
      ℝ (TensorL2 r s g) :=
  h_compact.hilbertEigenbasis
    (tensorResolventL2_isPositive g r s).isSymmetric (tensorResolventL2_injective g r s)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorResolventHilbertEigenbasisSigma_apply
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2 g r s))
    (i : TensorEigenIdx g r s) :
    tensorResolventHilbertEigenbasisSigma h_compact i =
      tensorResolventEigenbasisVec h_compact i := by
  exact h_compact.hilbertEigenbasis_apply
    (tensorResolventL2_isPositive g r s).isSymmetric (tensorResolventL2_injective g r s) i

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventHilbertEigenbasisSigma_ofCompact_isEigenvector
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2 g r s))
    (i : TensorEigenIdx g r s) :
    tensorResolventL2 g r s
        (tensorResolventHilbertEigenbasisSigma h_compact i) =
      i.1.val •
        tensorResolventHilbertEigenbasisSigma h_compact i := by
  exact h_compact.apply_hilbertEigenbasis
    (tensorResolventL2_isPositive g r s).isSymmetric (tensorResolventL2_injective g r s) i

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
