/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Scalar.Compactness
import ReasLib.Analysis.InnerProductSpace.CompactSpectrum

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem resolventL2_injective (g : SmoothRiemannianMetric I M) :
    Function.Injective (resolventL2 g) := by
  rw [resolventL2_eq_adjoint_comp, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.adjoint_comp_self_injective_iff]
  exact resolvent_injective g

def NonzeroResolventEigenvalue (g : SmoothRiemannianMetric I M) : Type _ :=
  Module.End.Eigenvalues (resolventL2 g).toLinearMap

namespace NonzeroResolventEigenvalue

variable {g : SmoothRiemannianMetric I M}

def val (μ : NonzeroResolventEigenvalue g) : ℝ := μ.1

omit [NeZero (Module.finrank ℝ E)] in
lemma val_ne_zero (μ : NonzeroResolventEigenvalue g) :
    μ.val ≠ 0 := (resolventL2 g).eigenvalue_ne_zero_of_injective (resolventL2_injective g) μ.2

omit [NeZero (Module.finrank ℝ E)] in
lemma hasEigenvalue (μ : NonzeroResolventEigenvalue g) :
    Module.End.HasEigenvalue
      ((resolventL2 g).toLinearMap) μ.val :=
  μ.2

omit [NeZero (Module.finrank ℝ E)] in
@[ext] lemma ext (μ ν : NonzeroResolventEigenvalue g)
    (h : μ.val = ν.val) : μ = ν := Subtype.ext h

end NonzeroResolventEigenvalue

instance NonzeroResolventEigenvalue.instCountable
    (g : SmoothRiemannianMetric I M) :
    Countable (NonzeroResolventEigenvalue g) := by
  exact ((resolventL2_isCompactOperator g).countable_eigenvalues_of_injective
    (resolventL2_isPositive g).isSymmetric (resolventL2_injective g)).to_subtype

noncomputable instance NonzeroResolventEigenvalue.instEncodable
    (g : SmoothRiemannianMetric I M) :
    Encodable (NonzeroResolventEigenvalue g) :=
  Encodable.ofCountable _

omit [NeZero (Module.finrank ℝ E)] in
theorem nonzeroResolventEigenvalue_pos
    {g : SmoothRiemannianMetric I M}
    (μ : NonzeroResolventEigenvalue g) :
    0 < μ.val := by
  obtain ⟨u, hu_mem, hu_ne⟩ := μ.hasEigenvalue.exists_hasEigenvector
  exact (resolvent_eigenvalue_nonneg g hu_mem hu_ne).lt_of_ne μ.val_ne_zero.symm

omit [NeZero (Module.finrank ℝ E)] in
theorem nonzeroResolventEigenvalue_le_one
    {g : SmoothRiemannianMetric I M}
    (μ : NonzeroResolventEigenvalue g) :
    μ.val ≤ 1 := by
  obtain ⟨u, hu_mem, hu_ne⟩ := μ.hasEigenvalue.exists_hasEigenvector
  exact resolvent_eigenvalue_le_one g hu_mem hu_ne

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianEigenvalueOf_nonneg
    {g : SmoothRiemannianMetric I M}
    (μ : NonzeroResolventEigenvalue g) :
    0 ≤ laplacianEigenvalueOf μ.val := by
  exact div_nonneg (sub_nonneg.mpr (nonzeroResolventEigenvalue_le_one μ))
    (nonzeroResolventEigenvalue_pos μ).le

instance NonzeroResolventEigenvalue.instFiniteDimensional
    {g : SmoothRiemannianMetric I M}
    (μ : NonzeroResolventEigenvalue g) :
    FiniteDimensional ℝ
      (resolventEigenspace g μ.val) :=
  (resolventL2_isCompactOperator g).finiteDimensional_eigenspace_of_injective
    (resolventL2_injective g) μ

namespace Spectral

abbrev EigenIdx (g : SmoothRiemannianMetric I M) : Type _ :=
  Σ μ : NonzeroResolventEigenvalue g,
    Fin (Module.finrank ℝ (resolventEigenspace g μ.val))

noncomputable abbrev EigenIdx.lambda
    {g : SmoothRiemannianMetric I M}
    (i : EigenIdx g) : ℝ :=
  laplacianEigenvalueOf i.fst.val

omit [NeZero (Module.finrank ℝ E)] in
theorem EigenIdx.lambda_nonneg
    {g : SmoothRiemannianMetric I M}
    (i : EigenIdx g) :
    0 ≤ EigenIdx.lambda i :=
  laplacianEigenvalueOf_nonneg i.fst

end Spectral

noncomputable def resolventHilbertEigenbasisSigma
    (g : SmoothRiemannianMetric I M) :
    HilbertBasis
      (Spectral.EigenIdx g)
      ℝ (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :=
  (resolventL2_isCompactOperator g).hilbertEigenbasis
    (resolventL2_isPositive g).isSymmetric (resolventL2_injective g)

theorem resolventL2_apply_resolventHilbertEigenbasisSigma
    (g : SmoothRiemannianMetric I M)
    (i : Spectral.EigenIdx g) :
    resolventL2 g
        (resolventHilbertEigenbasisSigma g i) =
      i.1.val • resolventHilbertEigenbasisSigma g i := by
  exact (resolventL2_isCompactOperator g).apply_hilbertEigenbasis
    (resolventL2_isPositive g).isSymmetric (resolventL2_injective g) i

private lemma laplacianEigenfunction_mem
    (g : SmoothRiemannianMetric I M)
    (i : Spectral.EigenIdx g) :
    (i.1.val)⁻¹ • resolvent g
        (resolventHilbertEigenbasisSigma g i) ∈
      laplacianDomain g := by
  rw [laplacianDomain_mem_iff]
  refine ⟨(i.1.val)⁻¹ • resolventHilbertEigenbasisSigma g i, ?_⟩
  rw [(resolvent g).map_smul]

noncomputable def laplacianEigenfunction
    (g : SmoothRiemannianMetric I M)
    (i : Spectral.EigenIdx g) :
    laplacianDomain g :=
  ⟨(i.1.val)⁻¹ • resolvent g
      (resolventHilbertEigenbasisSigma g i),
    laplacianEigenfunction_mem g i⟩

theorem H1ComplToLp_laplacianEigenfunction
    (g : SmoothRiemannianMetric I M)
    (i : Spectral.EigenIdx g) :
    H1ComplToLp g
        (laplacianEigenfunction g i :
          H1Compl g) =
      resolventHilbertEigenbasisSigma g i := by
  change H1ComplToLp g
      ((i.1.val)⁻¹ • resolvent g (resolventHilbertEigenbasisSigma g i)) = _
  rw [map_smul, ← resolventL2_apply, resolventL2_apply_resolventHilbertEigenbasisSigma,
    smul_smul, inv_mul_cancel₀ i.1.val_ne_zero, one_smul]

theorem laplacianOp_laplacianEigenfunction
    (g : SmoothRiemannianMetric I M)
    (i : Spectral.EigenIdx g) :
    laplacianOp g
        (laplacianEigenfunction g i) =
      -(laplacianEigenvalueOf i.1.val) •
        resolventHilbertEigenbasisSigma g i := by
  have h_mem : resolventHilbertEigenbasisSigma g i ∈
      resolventEigenspace g i.1.val := by
    exact (mem_resolventEigenspace_iff g i.1.val _).mpr
      (resolventL2_apply_resolventHilbertEigenbasisSigma g i)
  exact laplacianOp_of_resolventEigenvector_lift g i.1.val_ne_zero h_mem

theorem laplacianOp_inner_eigenbasis
    (g : SmoothRiemannianMetric I M)
    (u_h : laplacianDomain g)
    (i : Spectral.EigenIdx g) :
    ⟪resolventHilbertEigenbasisSigma g i,
      laplacianOp g u_h⟫_ℝ =
      -(laplacianEigenvalueOf i.1.val) *
        ⟪resolventHilbertEigenbasisSigma g i,
          H1ComplToLp g (u_h : H1Compl g)⟫_ℝ := by
  have h := laplacianOp_symmetric g
    (laplacianEigenfunction g i) u_h
  rw [H1ComplToLp_laplacianEigenfunction,
    laplacianOp_laplacianEigenfunction, real_inner_smul_left] at h
  exact h

theorem exists_laplacianDomain_lift_iff_inner_eigenbasis
    {g : SmoothRiemannianMetric I M}
    {u w : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)} :
    (∃ u_h : laplacianDomain g,
      H1ComplToLp g (u_h : H1Compl g) = u ∧
        laplacianOp g u_h = w) ↔
      ∀ i : Spectral.EigenIdx g,
        ⟪resolventHilbertEigenbasisSigma g i, w⟫_ℝ =
          -(laplacianEigenvalueOf i.1.val) *
            ⟪resolventHilbertEigenbasisSigma g i, u⟫_ℝ := by
  constructor
  · rintro ⟨u_h, hu_h, hw⟩ i
    rw [← hu_h, ← hw]
    exact laplacianOp_inner_eigenbasis g u_h i
  · intro hcoeff
    let z := u - w
    let u_h : laplacianDomain g :=
      ⟨resolvent g z,
        (laplacianDomain_mem_iff g).mpr ⟨z, rfl⟩⟩
    have hu_h : H1ComplToLp g (u_h : H1Compl g) = u := by
      set b := resolventHilbertEigenbasisSigma g
      apply b.repr.injective
      ext i
      rw [b.repr_apply_apply, b.repr_apply_apply]
      change ⟪b i, H1ComplToLp g
        (resolvent g z)⟫_ℝ = ⟪b i, u⟫_ℝ
      rw [← resolventL2_apply]
      rw [← (resolventL2_isPositive g).isSymmetric.apply_clm]
      change ⟪resolventL2 g
        (resolventHilbertEigenbasisSigma g i), z⟫_ℝ = ⟪b i, u⟫_ℝ
      rw [resolventL2_apply_resolventHilbertEigenbasisSigma,
        real_inner_smul_left]
      change i.1.val * ⟪b i, u - w⟫_ℝ = ⟪b i, u⟫_ℝ
      rw [inner_sub_right, hcoeff]
      have hmul : i.1.val * (1 + laplacianEigenvalueOf i.1.val) = 1 := by
        unfold laplacianEigenvalueOf
        field_simp [i.1.val_ne_zero]
        ring
      calc
        i.1.val * (⟪b i, u⟫_ℝ -
            (-(laplacianEigenvalueOf i.1.val) * ⟪b i, u⟫_ℝ)) =
            (i.1.val * (1 + laplacianEigenvalueOf i.1.val)) * ⟪b i, u⟫_ℝ := by ring
        _ = ⟪b i, u⟫_ℝ := by rw [hmul, one_mul]
    refine ⟨u_h, hu_h, ?_⟩
    change laplacianOp g
      ⟨resolvent g z,
        (laplacianDomain_mem_iff g).mpr ⟨z, rfl⟩⟩ = w
    rw [laplacianOp_resolvent, hu_h]
    change u - (u - w) = w
    abel

end Laplacian
end Analysis
end DifferentialGeometry

end
