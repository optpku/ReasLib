/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.InverseProblems.SingularFourierDecay
public import ReasLib.Analysis.InverseProblems.SingularValueDecay
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.PNat.Equiv
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Spectral source conditions

The weighted source series divides each squared right singular coefficient by the
corresponding squared singular value. For vectors orthogonal to the kernel,
summability characterizes membership in the range of the adjoint. If squared
singular values and squared coefficients obey exact power laws with exponents
`p` and `q` and the coefficient prefactor is nonzero, summability holds exactly
when `q > p + 1`.

The module also defines the associated squared source quantities as series sums,
using inverse squares for the adjoint source condition and inverse fourth powers
for the normal operator source quantity.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

noncomputable section

namespace ContinuousLinearMap.SingularSystem

universe u v

variable {H₁ : Type u} {H₂ : Type v}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
variable {K : H₁ →L[ℝ] H₂}

/-- The weighted source-condition series of `fTrue` for an infinite singular
system `S` is the quotient of the squared generalized Fourier coefficients
by the squared singular values at positive indices. -/
@[expose]
def weightedSourceSeries
    (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁) : ℕ+ → ℝ :=
  fun i ↦
    S.generalizedFourierCoefficientSequence h_length fTrue i ^ 2 /
      (S.singularValueSequence h_length i ^ 2)

/-- At a positive index `i`, the weighted source-condition term is the squared
generalized Fourier coefficient of `fTrue` divided by the squared singular value. -/
@[simp] theorem weightedSourceSeries_apply
    (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁) (i : ℕ+) :
    S.weightedSourceSeries h_length fTrue i =
      S.generalizedFourierCoefficientSequence h_length fTrue i ^ 2 /
        (S.singularValueSequence h_length i ^ 2) :=
  rfl

/-- If the squared singular values and squared generalized Fourier coefficients
have exact algebraic decay with exponents `p` and `q`, respectively, and the
Fourier prefactor `b` is nonzero, the weighted source-condition series is
summable exactly when `q > p + 1`. -/
theorem weightedSourceSeriesSummable_iff_decayThreshold
    (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁)
    {b c p q : ℝ}
    (h_singularDecay : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (h_fourierDecay : S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q)
    (hb : b ≠ 0) :
    Summable (S.weightedSourceSeries h_length fTrue) ↔ q > p + 1 := by
  have hσ_pos : 0 < S.singularValueSequence h_length 1 := by
    simpa using S.singularValue_pos (S.positiveIndex h_length 1)
  have hc_pos : 0 < c := by
    have h_at_one : S.singularValueSequence h_length 1 ^ 2 = c := by
      simpa using h_singularDecay 1
    exact h_at_one ▸ sq_pos_of_pos hσ_pos
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hbc_ne : b / c ≠ 0 := div_ne_zero hb hc_ne
  have hterm :
      ∀ i : ℕ+,
        S.weightedSourceSeries h_length fTrue i =
          (b / c) * (((i : ℝ) ^ (q - p))⁻¹) := by
    intro i
    have hi_pos : 0 < (i : ℝ) := by
      exact_mod_cast i.2
    have hi_ne : (i : ℝ) ≠ 0 := ne_of_gt hi_pos
    -- Rewrite the weighted coefficient using the decay laws and combine powers once.
    rw [weightedSourceSeries_apply, h_fourierDecay i, h_singularDecay i]
    calc
      b * (i : ℝ) ^ (-q) / (c * (i : ℝ) ^ (-p))
          = b * (i : ℝ) ^ (-q) * (((i : ℝ) ^ (-p))⁻¹ * c⁻¹) := by
              rw [div_eq_mul_inv, mul_inv_rev]
      _ = b * (i : ℝ) ^ (-q) * ((i : ℝ) ^ p * c⁻¹) := by
            rw [Real.rpow_neg (le_of_lt hi_pos) p]
            simp
      _ = (b / c) * ((i : ℝ) ^ (-q) * (i : ℝ) ^ p) := by
            rw [div_eq_mul_inv]
            ring
      _ = ((i : ℝ) ^ (p - q)) * (b / c) := by
            rw [mul_comm, ← Real.rpow_add hi_pos]
            simp [sub_eq_add_neg, add_comm]
      _ = (b / c) * ((i : ℝ) ^ (p - q)) := by
            ring
      _ = (b / c) * (((i : ℝ) ^ (q - p))⁻¹) := by
            rw [show p - q = -(q - p) by ring, Real.rpow_neg (le_of_lt hi_pos) (q - p)]
  have habs :
      (fun n : ℕ ↦ (b / c) * (1 / |(n : ℝ) + 1| ^ (q - p))) =
        fun n : ℕ ↦ (b / c) * ((((n : ℝ) + 1) ^ (q - p))⁻¹) := by
    funext n
    have hn_nonneg : 0 ≤ (n : ℝ) + 1 := by
      positivity
    simp [one_div, abs_of_nonneg hn_nonneg]
  have hs_shift :
      Summable (fun n : ℕ ↦ (b / c) * ((((n : ℝ) + 1) ^ (q - p))⁻¹)) ↔
        1 < q - p := by
    rw [← habs]
    exact
      (summable_mul_left_iff (a := b / c) (f := fun n : ℕ ↦ 1 / |(n : ℝ) + 1| ^ (q - p))
        hbc_ne).trans (Real.summable_one_div_nat_add_rpow 1 (q - p))
  have hreindex :
      (fun n : ℕ => S.weightedSourceSeries h_length fTrue (Equiv.pnatEquivNat.symm n)) =
        fun n : ℕ ↦ (b / c) * ((((n : ℝ) + 1) ^ (q - p))⁻¹) := by
    funext n
    simpa [Equiv.pnatEquivNat, Nat.succPNat_coe] using
      hterm (Equiv.pnatEquivNat.symm n)
  have hs_pnat :
      Summable (S.weightedSourceSeries h_length fTrue) ↔
        Summable (fun n : ℕ ↦ (b / c) * ((((n : ℝ) + 1) ^ (q - p))⁻¹)) := by
    constructor <;> intro hs
    · have hs' :
          Summable fun n : ℕ =>
            S.weightedSourceSeries h_length fTrue (Equiv.pnatEquivNat.symm n) :=
        Equiv.pnatEquivNat.symm.summable_iff.mpr hs
      exact hreindex ▸ hs'
    · have hs' :
          Summable fun n : ℕ =>
            S.weightedSourceSeries h_length fTrue (Equiv.pnatEquivNat.symm n) :=
        hreindex.symm ▸ hs
      exact Equiv.pnatEquivNat.symm.summable_iff.mp hs'
  calc
    Summable (S.weightedSourceSeries h_length fTrue)
        ↔ Summable (fun n : ℕ ↦ (b / c) * ((((n : ℝ) + 1) ^ (q - p))⁻¹)) := hs_pnat
    _ ↔ 1 < q - p := hs_shift
    _ ↔ q > p + 1 := by
          constructor <;> intro h <;> linarith

/-- For an infinite singular system, positive integers enumerate the internal
singular indices bijectively, with the first positive integer at index zero. -/
private noncomputable def positiveIndexEquiv
    (S : SingularSystem K) (h_length : S.length = ⊤) : ℕ+ ≃ S.Index where
  toFun := S.positiveIndex h_length
  invFun := fun j ↦ j.1.toNat.succPNat
  left_inv := by
    intro i
    change (S.positiveIndex h_length i : ℕ∞).toNat.succPNat = i
    rw [positiveIndex_apply, coe_natIndex, ENat.toNat_natCast, PNat.succPNat_natPred]
  right_inv := by
    intro j
    have hj_lt : (j : ℕ∞) < ⊤ := by
      simpa [h_length] using j.2
    apply Subtype.ext
    have hj_ne_top : (j : ℕ∞) ≠ ⊤ := ne_of_lt hj_lt
    rw [positiveIndex_succPNat, coe_natIndex, ENat.natCast_toNat hj_ne_top]

/-- The weighted source term of the adjoint image of a vector in the range
closure is the squared coefficient of that vector in the left singular basis. -/
private theorem weightedSourceSeries_adjoint_apply
    (S : SingularSystem K) (h_length : S.length = ⊤)
    (y : K.range.topologicalClosure) (i : ℕ+) :
    S.weightedSourceSeries h_length (K.adjoint (y : H₂)) i =
      (inner ℝ (S.leftBasis (S.positiveIndex h_length i) : H₂) (y : H₂)) ^ 2 := by
  have hs_ne : S.singularValueSequence h_length i ≠ 0 := by
    exact ne_of_gt (S.singularValue_pos (S.positiveIndex h_length i))
  have hcoeff :
      S.generalizedFourierCoefficientSequence h_length (K.adjoint (y : H₂)) i =
        S.singularValueSequence h_length i *
          inner ℝ (S.leftBasis (S.positiveIndex h_length i) : H₂) (y : H₂) := by
    -- Rewrite the adjoint coefficient through the singular-system relation.
    rw [generalizedFourierCoefficientSequence, singularValueSequence]
    rw [K.adjoint_inner_right, S.map_right]
    simpa using
      (inner_smul_left
        (r := (S.singularValue (S.positiveIndex h_length i) : ℝ))
        (x := (S.leftBasis (S.positiveIndex h_length i) : H₂))
        (y := (y : H₂)))
  -- Cancel the nonzero singular value after rewriting the numerator.
  rw [weightedSourceSeries_apply, hcoeff]
  field_simp [hs_ne]

/-- Summability of the weighted source series gives a vector in the range
closure whose left singular coefficients are the right singular coefficients
of `fTrue` divided by the corresponding singular values. -/
private theorem closureWitnessOfWeightedSourceSeriesSummable
    (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁)
    (hs : Summable (S.weightedSourceSeries h_length fTrue)) :
    ∃ y : K.range.topologicalClosure, ∀ j : S.Index,
      inner ℝ (S.leftBasis j : H₂) (y : H₂) =
        inner ℝ (S.rightBasis j : H₁) fTrue / S.singularValue j := by
  let e : ℕ+ ≃ S.Index := positiveIndexEquiv S h_length
  let coeff : S.Index → ℝ := fun j ↦
    inner ℝ (S.rightBasis j : H₁) fTrue / S.singularValue j
  have hs_reindexed :
      Summable fun j : S.Index ↦ S.weightedSourceSeries h_length fTrue (e.symm j) :=
    e.symm.summable_iff.mpr hs
  have hcoeffSq :
      Summable fun j : S.Index ↦ (coeff j) ^ 2 := by
    refine hs_reindexed.congr ?_
    intro j
    have hindex : S.natIndex h_length (e.symm j).natPred = j := by
      rw [← positiveIndex_apply]
      exact e.apply_symm_apply j
    have hs_ne : S.singularValue j ≠ 0 := ne_of_gt (S.singularValue_pos j)
    -- At the transported index, the weighted term is the squared normalized coefficient.
    rw [weightedSourceSeries_apply, generalizedFourierCoefficientSequence_apply,
      singularValueSequence_apply, hindex]
    dsimp [coeff]
    field_simp [hs_ne]
  have hcoeffMem :
      Memℓp coeff (2 : ENNReal) := by
    have hcoeffNorm :
        Summable fun j : S.Index ↦ ‖coeff j‖ ^ (2 : ℝ) := by
      simpa [sq_abs] using hcoeffSq
    rw [memℓp_gen_iff (p := (2 : ENNReal)) (by norm_num : 0 < ((2 : ENNReal).toReal))]
    simpa using hcoeffNorm
  let coeffVec : lp (fun _ : S.Index ↦ ℝ) 2 := ⟨coeff, hcoeffMem⟩
  refine ⟨S.leftBasis.repr.symm coeffVec, ?_⟩
  intro j
  -- Read off the chosen coefficients from the Hilbert-basis representation.
  have hrepr_raw :
      S.leftBasis.repr (S.leftBasis.repr.symm coeffVec) = coeffVec := by
    exact S.leftBasis.repr.apply_symm_apply coeffVec
  calc
    inner ℝ (S.leftBasis j : H₂) (S.leftBasis.repr.symm coeffVec : H₂)
        = S.leftBasis.repr (S.leftBasis.repr.symm coeffVec) j := by
            symm
            exact HilbertBasis.repr_apply_apply S.leftBasis (S.leftBasis.repr.symm coeffVec) j
    _ = coeffVec j := by
          exact congrArg (fun f : lp (fun _ : S.Index ↦ ℝ) 2 => f j) hrepr_raw
    _ = inner ℝ (S.rightBasis j : H₁) fTrue / S.singularValue j := by
          rfl

/-- For `fTrue` in the orthogonal complement of the kernel, a vector in the range
closure with the prescribed normalized left singular coefficients has adjoint
image `fTrue`. -/
private theorem adjoint_eq_of_leftBasisCoefficients
    (S : SingularSystem K) (_h_length : S.length = ⊤) (fTrue : H₁)
    (h_mem_kerOrth : fTrue ∈ K.kerᗮ)
    (y : K.range.topologicalClosure)
    (hy : ∀ j : S.Index,
      inner ℝ (S.leftBasis j : H₂) (y : H₂) =
        inner ℝ (S.rightBasis j : H₁) fTrue / S.singularValue j) :
    K.adjoint (y : H₂) = fTrue := by
  have hy_adjoint_mem : K.adjoint (y : H₂) ∈ K.kerᗮ := by
    -- Vectors in `K.range.topologicalClosure` map into `K.kerᗮ` under the adjoint.
    rw [K.orthogonal_ker]
    exact subset_closure ⟨(y : H₂), rfl⟩
  let lhs : K.kerᗮ := ⟨K.adjoint (y : H₂), hy_adjoint_mem⟩
  let rhs : K.kerᗮ := ⟨fTrue, h_mem_kerOrth⟩
  have hrepr : lhs = rhs := by
    apply S.rightBasis.repr.injective
    ext j
    have hs_ne : S.singularValue j ≠ 0 := ne_of_gt (S.singularValue_pos j)
    -- Compare the right-basis coefficients on `K.kerᗮ`.
    calc
      S.rightBasis.repr lhs j
          = inner ℝ (S.rightBasis j : H₁) (K.adjoint (y : H₂)) := by
              simpa [lhs] using (HilbertBasis.repr_apply_apply S.rightBasis lhs j)
      _ = inner ℝ (K (S.rightBasis j : H₁)) (y : H₂) := by
            rw [K.adjoint_inner_right]
      _ = inner ℝ ((S.singularValue j : ℝ) • (S.leftBasis j : H₂)) (y : H₂) := by
            simpa using congrArg (fun x : H₂ ↦ inner ℝ x (y : H₂)) (S.map_right j)
      _ = S.singularValue j * inner ℝ (S.leftBasis j : H₂) (y : H₂) := by
            simpa using
              (inner_smul_left
                (r := (S.singularValue j : ℝ))
                (x := (S.leftBasis j : H₂))
                (y := (y : H₂)))
      _ = S.singularValue j * (inner ℝ (S.rightBasis j : H₁) fTrue / S.singularValue j) := by
            rw [hy j]
      _ = inner ℝ (S.rightBasis j : H₁) fTrue := by
            field_simp [hs_ne]
      _ = S.rightBasis.repr rhs j := by
            simpa [rhs] using (HilbertBasis.repr_apply_apply S.rightBasis rhs j).symm
  exact congrArg (fun z : K.kerᗮ ↦ (z : H₁)) hrepr

/-- For an infinite singular system of a continuous linear map between real
Hilbert spaces, a vector in the orthogonal complement of the kernel belongs to
the adjoint range exactly when its weighted source series is summable. -/
theorem adjoint_mem_range_iff_weightedSourceSeriesSummable
    (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁)
    (h_mem_kerOrth : fTrue ∈ K.kerᗮ) :
    fTrue ∈ K.adjoint.range ↔ Summable (S.weightedSourceSeries h_length fTrue) := by
  constructor
  · rintro ⟨g, rfl⟩
    let y : K.range.topologicalClosure := K.range.topologicalClosure.orthogonalProjectionOnto g
    let z : K.range.topologicalClosureᗮ := K.range.topologicalClosureᗮ.orthogonalProjectionOnto g
    have hy_eq : (y : H₂) = K.range.topologicalClosure.starProjection g := by
      rfl
    have hz_eq : (z : H₂) = K.range.topologicalClosureᗮ.starProjection g := by
      rfl
    have hy_split :
        (y : H₂) + (z : H₂) = g := by
      calc
        (y : H₂) + (z : H₂)
            = K.range.topologicalClosure.starProjection g +
                K.range.topologicalClosureᗮ.starProjection g := by
                  rw [hy_eq, hz_eq]
        _ = g := K.range.topologicalClosure.starProjection_add_starProjection_orthogonal g
    have hz_closureOrth : (z : H₂) ∈ K.range.topologicalClosureᗮ := z.property
    have hz_orth : (z : H₂) ∈ K.rangeᗮ := by
      simpa [Submodule.orthogonal_closure] using hz_closureOrth
    have hz_zero : K.adjoint (z : H₂) = 0 := by
      -- The orthogonal complement of the range is exactly the kernel of `K.adjoint`.
      have hz_ker : (z : H₂) ∈ K.adjoint.ker := by
        simpa [K.orthogonal_range] using hz_orth
      exact LinearMap.mem_ker.mp hz_ker
    have h_adjoint_eq :
        K.adjoint g = K.adjoint (y : H₂) := by
      -- Replace the witness by its range-closure component.
      calc
        K.adjoint g = K.adjoint ((y : H₂) + (z : H₂)) := by
          rw [hy_split]
        _ = K.adjoint (y : H₂) + K.adjoint (z : H₂) := by
          rw [map_add]
        _ = K.adjoint (y : H₂) := by simp [hz_zero]
    let e : ℕ+ ≃ S.Index := positiveIndexEquiv S h_length
    have hy_summable_idx :
        Summable fun j : S.Index ↦
          inner ℝ (S.leftBasis j : H₂) (y : H₂) *
            inner ℝ (S.leftBasis j : H₂) (y : H₂) := by
      simpa [real_inner_comm] using S.leftBasis.summable_inner_mul_inner y y
    have hy_summable :
        Summable fun i : ℕ+ ↦
          (inner ℝ (S.leftBasis (S.positiveIndex h_length i) : H₂) (y : H₂)) ^ 2 := by
      have := e.summable_iff.mpr hy_summable_idx
      refine this.congr ?_
      intro i
      change inner ℝ (S.leftBasis (e i) : H₂) (y : H₂) *
          inner ℝ (S.leftBasis (e i) : H₂) (y : H₂) =
        (inner ℝ (S.leftBasis (S.positiveIndex h_length i) : H₂) (y : H₂)) ^ 2
      rw [show e i = S.positiveIndex h_length i by rfl, pow_two]
    have hy_weighted :
        Summable (S.weightedSourceSeries h_length (K.adjoint (y : H₂))) := by
      exact hy_summable.congr (fun i ↦ (weightedSourceSeries_adjoint_apply S h_length y i).symm)
    have hweighted_eq :
        S.weightedSourceSeries h_length (K.adjoint g) =
          S.weightedSourceSeries h_length (K.adjoint (y : H₂)) := by
      ext i
      simp [weightedSourceSeries, generalizedFourierCoefficientSequence, h_adjoint_eq]
    -- Rewrite the weighted series using the projected witness.
    exact hweighted_eq.symm ▸ hy_weighted
  · intro hs
    rcases closureWitnessOfWeightedSourceSeriesSummable S h_length fTrue hs with ⟨y, hy⟩
    refine ⟨(y : H₂), ?_⟩
    -- The constructed closure witness has exactly the right adjoint image.
    exact adjoint_eq_of_leftBasisCoefficients S h_length fTrue h_mem_kerOrth y hy

end ContinuousLinearMap.SingularSystem

namespace TikhonovEstimation

universe u v

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The spectral source series for `K* K` divides the squared generalized Fourier
coefficients of `fTrue` by the fourth powers of the singular values of the infinite system `S`. -/
@[expose] def adjointCompSourceSeries
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H) : ℕ+ → ℝ :=
  fun i ↦
    S.generalizedFourierCoefficientSequence h_length fTrue i ^ 2 /
      (S.singularValueSequence h_length i ^ 4)

/-- At positive index `i`, the spectral source term is the squared generalized Fourier
coefficient of `fTrue` divided by the fourth power of the singular value. -/
@[simp] theorem adjointCompSourceSeries_apply
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H) (i : ℕ+) :
    adjointCompSourceSeries S h_length fTrue i =
      S.generalizedFourierCoefficientSequence h_length fTrue i ^ 2 /
        (S.singularValueSequence h_length i ^ 4) :=
  rfl

/-- The squared `K* K` spectral source term is the totalized sum of the squared generalized
Fourier coefficients weighted by the inverse fourth powers of the singular values. -/
@[expose] def adjointCompSourceNormSq
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H) : ℝ :=
  tsum (adjointCompSourceSeries S h_length fTrue)

/-- The squared spectral source term equals the totalized sum of the fourth-power-weighted series. -/
@[simp] theorem adjointCompSourceNormSq_def
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H) :
    adjointCompSourceNormSq S h_length fTrue =
      tsum (adjointCompSourceSeries S h_length fTrue) :=
  rfl

end TikhonovEstimation

namespace TikhonovDiscrepancy

universe u v

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {K : H →L[ℝ] F}

/-- The squared spectral source term `‖f_true‖_{K*}^2` for an infinite singular system
is the totalized sum of squared Fourier coefficients weighted by inverse squared singular values. -/
@[expose]
def sourceConditionNormSq
    (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H) : ℝ :=
  tsum (S.weightedSourceSeries h_length fTrue)

/-- The defining formula for `sourceConditionNormSq`. -/
theorem sourceConditionNormSq_def
    (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H) :
    sourceConditionNormSq S h_length fTrue =
      tsum (S.weightedSourceSeries h_length fTrue) := by
  -- Unfold the source-condition scalar.
  rfl

/-- A prescribed squared spectral source norm `normKStarSq` agrees with the
weighted singular-system sum for `fTrue` at every natural index. -/
@[expose]
def HasSourceConditionNormSq
    {Kseq : ℕ → H →L[ℝ] F}
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (Kseq n))
    (h_length : ∀ n, (S n).length = ⊤) (fTrue : H) (normKStarSq : ℝ) : Prop :=
  ∀ n, sourceConditionNormSq (S n) (h_length n) fTrue = normKStarSq

/-- The defining pointwise characterization of `HasSourceConditionNormSq`. -/
theorem hasSourceConditionNormSq_iff
    {Kseq : ℕ → H →L[ℝ] F}
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (Kseq n))
    (h_length : ∀ n, (S n).length = ⊤) (fTrue : H) (normKStarSq : ℝ) :
    HasSourceConditionNormSq S h_length fTrue normKStarSq ↔
      ∀ n, sourceConditionNormSq (S n) (h_length n) fTrue = normKStarSq := by
  -- The fixed-source scalar owner is definitionally pointwise.
  rfl

end TikhonovDiscrepancy
