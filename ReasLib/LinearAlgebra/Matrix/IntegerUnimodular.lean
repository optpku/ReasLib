/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Sign.Basic
import Mathlib
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import ReasLib.Optimization.MixedInteger
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Integer unimodular matrices

A rectangular integer matrix is unimodular here when it has full row rank
and each maximal column minor is in `{0, 1, -1}`. In the square case this is
equivalent to having determinant `±1` and to having an integral two-sided
inverse.

The module also characterizes the square case by whether multiplication
reflects integrality of real coordinate vectors. For a nonsingular integer
matrix with determinant outside `{1, -1}`, some column of its rational
inverse is nonintegral.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer
  Programming*, Section 1.5.
-/

@[expose] public section

namespace Matrix

section

open scoped Matrix IntegerVectorNotation

variable {m n : ℕ}


open scoped Matrix IntegerVectorNotation

/-- For a square integer matrix, unit determinant is equivalent to an integral two-sided inverse. -/
theorem isUnit_det_iff_exists_int_inverse (U : Matrix (Fin n) (Fin n) ℤ) :
    IsUnit U.det ↔ ∃ V : Matrix (Fin n) (Fin n) ℤ, U * V = 1 ∧ V * U = 1 := by
  constructor
  · intro hU
    exact ⟨U⁻¹, U.mul_nonsing_inv hU, U.nonsing_inv_mul hU⟩
  · rintro ⟨V, hUV, _⟩
    exact Matrix.isUnit_det_of_right_inverse hUV

/-- Two integral two-sided inverses have unit determinants simultaneously. -/
theorem isUnit_det_iff_inverse_isUnit_det
    {U V : Matrix (Fin n) (Fin n) ℤ}
    (hUV : U * V = 1) (hVU : V * U = 1) :
    IsUnit U.det ↔ IsUnit V.det := by
  constructor
  · intro _; exact Matrix.isUnit_det_of_right_inverse hVU
  · intro _; exact Matrix.isUnit_det_of_right_inverse hUV

/-! Integer matrices whose maximal minors are signed units and have full row rank. -/

/-- An integer matrix has full row rank and every maximal column minor is a signed integer. -/
structure IsIntegerUnimodular (A : Matrix (Fin m) (Fin n) ℤ) : Prop where
  /-- The matrix has full row rank. -/
  rank_eq : A.rank = m
  /-- Every maximal column minor is in the range of `SignType.cast`. -/
  det_submatrix_mem :
    ∀ cols : Fin m ↪ Fin n,
      (A.submatrix id cols).det ∈ Set.range (SignType.cast : SignType → ℤ)

/-- Build an integer unimodular witness from full row rank and signed maximal minors. -/
def IsIntegerUnimodular.ofConditions {A : Matrix (Fin m) (Fin n) ℤ} (hRank : A.rank = m)
    (hDet :
      ∀ cols : Fin m ↪ Fin n,
        (A.submatrix id cols).det ∈ Set.range (SignType.cast : SignType → ℤ)) :
    A.IsIntegerUnimodular where
  rank_eq := hRank
  det_submatrix_mem := hDet

/-- The integer unimodularity predicate is equivalent to its rank and minor conditions. -/
theorem isIntegerUnimodular_iff (A : Matrix (Fin m) (Fin n) ℤ) :
    A.IsIntegerUnimodular ↔
      A.rank = m ∧
        ∀ cols : Fin m ↪ Fin n,
          (A.submatrix id cols).det ∈ Set.range (SignType.cast : SignType → ℤ) := by
  constructor
  · intro hA
    exact ⟨hA.rank_eq, hA.det_submatrix_mem⟩
  · rintro ⟨hRank, hDet⟩
    exact IsIntegerUnimodular.ofConditions hRank hDet

/-- An integer unimodular `m × n` matrix has at least as many columns as rows. -/
theorem IsIntegerUnimodular.width_le {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.IsIntegerUnimodular) :
    m ≤ n := by
  calc
    m = A.rank := hA.rank_eq.symm
    _ ≤ n := Matrix.rank_le_width A

/-- Every maximal column minor of an integer unimodular matrix is a signed integer. -/
theorem IsIntegerUnimodular.det_mem {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.IsIntegerUnimodular) (cols : Fin m ↪ Fin n) :
    (A.submatrix id cols).det ∈ Set.range (SignType.cast : SignType → ℤ) := by
  exact hA.det_submatrix_mem cols

/-- For a square integer matrix, integer unimodularity is equivalent to a unit determinant. -/
theorem isIntegerUnimodular_iff_isUnit_det (A : Matrix (Fin n) (Fin n) ℤ) :
    A.IsIntegerUnimodular ↔ IsUnit A.det := by
  classical
  constructor
  · intro hA
    have hCols : LinearIndependent ℤ A.col := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      calc
        Fintype.card (Fin n) = n := Fintype.card_fin n
        _ = A.rank := hA.rank_eq.symm
        _ = Module.finrank ℤ (Submodule.span ℤ (Set.range A.col)) :=
          A.rank_eq_finrank_span_cols
    have hDetNe : A.det ≠ 0 := by
      intro hDetZero
      obtain ⟨v, hv, hKernel⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).mpr hDetZero
      apply hv
      apply Matrix.mulVec_injective_iff.mpr hCols
      simpa using hKernel
    have hDetMem : A.det ∈ Set.range (SignType.cast : SignType → ℤ) := by
      simpa only [Matrix.submatrix_apply, Function.Embedding.coe_refl, id_eq,
        Matrix.submatrix_id_id] using
        hA.det_mem (Function.Embedding.refl (Fin n))
    obtain ⟨s, hs⟩ := hDetMem
    cases s with
    | zero =>
        exfalso
        apply hDetNe
        simpa using hs.symm
    | neg =>
        rw [← hs]
        simp
    | pos =>
        rw [← hs]
        simp
  · intro hDet
    have hMatrix : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hDet
    refine IsIntegerUnimodular.ofConditions ?_ ?_
    · simpa using Matrix.rank_of_isUnit A hMatrix
    · intro cols
      let e : Equiv.Perm (Fin n) := cols.equivOfFiniteSelfEmbedding
      have hMinor :
          (A.submatrix id cols).det = (Equiv.Perm.sign e : ℤ) * A.det := by
        rw [← Function.Embedding.toEmbedding_equivOfFiniteSelfEmbedding cols]
        change (A.submatrix id (e : Fin n → Fin n)).det = _
        exact Matrix.det_permute' e A
      have hMinorUnit : IsUnit (A.submatrix id cols).det := by
        rw [hMinor]
        exact (Units.isUnit (Equiv.Perm.sign e)).mul hDet
      rcases Int.isUnit_iff.mp hMinorUnit with hOne | hNegOne
      · have hPosCast : (SignType.cast SignType.pos : ℤ) = (A.submatrix id cols).det := by
          simpa using hOne.symm
        exact ⟨SignType.pos, hPosCast⟩
      · have hNegCast : (SignType.cast SignType.neg : ℤ) = (A.submatrix id cols).det := by
          simpa using hNegOne.symm
        exact ⟨SignType.neg, hNegCast⟩

end

section

variable {n : ℕ}
open scoped Matrix IntegerVectorNotation

/-- Integer matrices preserve the embedded integer lattice under the induced real action. -/
lemma integerMatrix_mulVec_mem_integerVectors
    (A : Matrix (Fin n) (Fin n) ℤ)
    {x : Fin n → ℝ}
    (hx : x ∈ ℤ^n) :
    A.map (Int.castRingHom ℝ) *ᵥ x ∈ ℤ^n := by
  rcases mem_integerVectors_iff.mp hx with ⟨z, rfl⟩
  -- Mapping commutes with matrix-vector multiplication, so the integral product is a witness.
  refine mem_integerVectors_iff.mpr ⟨A *ᵥ z, ?_⟩
  funext i
  exact (RingHom.map_mulVec (Int.castRingHom ℝ) A z i).symm

private lemma eq_zero_of_all_smul_mem_integerVectors
    (x : Fin n → ℝ)
    (hx : ∀ c : ℝ, c • x ∈ ℤ^n) :
    x = 0 := by
  ext i
  by_contra hxi
  have hhalf := (mem_integerVectors_iff_forall.mp (hx ((2 * x i)⁻¹))) i
  rcases hhalf with ⟨z, hz⟩
  have hcoordinate : ((2 * x i)⁻¹ • x) i = (1 / 2 : ℝ) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hxi]
    exact div_self hxi
  rw [hcoordinate] at hz
  have htwice : (2 : ℝ) * (z : ℝ) = 1 := by
    linarith
  have htwiceInt : (2 : ℤ) * z = 1 := by
    exact_mod_cast htwice
  omega

private lemma isUnit_det_of_reflects_integerVectors
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hreflect : ∀ x : Fin n → ℝ,
      A.map (Int.castRingHom ℝ) *ᵥ x ∈ ℤ^n → x ∈ ℤ^n) :
    IsUnit A.det := by
  classical
  let AReal : Matrix (Fin n) (Fin n) ℝ := A.map (Int.castRingHom ℝ)
  have hinjective : Function.Injective AReal.mulVec := by
    -- Every scalar multiple of a kernel vector is integral; the preceding scalar lemma kills it.
    intro x y hxy
    have hker : AReal *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have hzero : x - y = 0 := by
      apply eq_zero_of_all_smul_mem_integerVectors (x - y)
      intro c
      apply hreflect
      rw [Matrix.mulVec_smul, hker, smul_zero]
      refine mem_integerVectors_iff.mpr ⟨0, ?_⟩
      funext i
      simp
    exact sub_eq_zero.mp hzero
  have hAReal : IsUnit AReal := Matrix.mulVec_injective_iff_isUnit.mp hinjective
  have hsurjective : Function.Surjective AReal.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hAReal
  choose preimage hpreimage using fun j : Fin n ↦ hsurjective (Pi.single j 1)
  have hpreimageIntegral (j : Fin n) : preimage j ∈ ℤ^n := by
    apply hreflect
    rw [hpreimage]
    refine mem_integerVectors_iff.mpr ⟨(Pi.single j 1 : Fin n → ℤ), ?_⟩
    funext i
    by_cases hij : i = j
    · subst i
      simp
    · simp [hij]
  choose integralPreimage hintegralPreimage using fun j : Fin n ↦
    mem_integerVectors_iff.mp (hpreimageIntegral j)
  let B : Matrix (Fin n) (Fin n) ℤ := fun i j ↦ integralPreimage j i
  have hright : A * B = 1 := by
    -- The chosen integral columns map to the standard basis columns over `ℝ`.
    ext i j
    have hcol := congrFun (hpreimage j) i
    rw [hintegralPreimage j] at hcol
    simp only [AReal, Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
      Pi.single_apply] at hcol
    change (Finset.univ.sum fun k ↦ A i k * integralPreimage j k) = _
    rw [Matrix.one_apply]
    apply (Int.cast_injective (α := ℝ))
    simpa only [Int.coe_castRingHom, Int.cast_sum, Int.cast_mul, Int.cast_ite,
      Int.cast_one, Int.cast_zero] using hcol
  -- The integral right inverse gives the required determinant unit.
  exact Matrix.isUnit_det_of_right_inverse hright

/-- An integer square matrix has unit determinant exactly when its real linear action preserves and reflects membership in the embedded integer lattice. -/
theorem isUnit_det_iff_mulVec_mem_integerVectors (U : Matrix (Fin n) (Fin n) ℤ) :
    IsUnit U.det ↔
      ∀ x : Fin n → ℝ, (U.map (Int.castRingHom ℝ)) *ᵥ x ∈ ℤ^n ↔ x ∈ ℤ^n := by
  constructor
  · intro hU x
    rcases (isUnit_det_iff_exists_int_inverse U).mp hU with ⟨V, hUV, hVU⟩
    constructor
    · intro hUx
      -- Apply the integral inverse action and cancel the mapped product.
      have hVx := integerMatrix_mulVec_mem_integerVectors V hUx
      have hmapVU :
          V.map (Int.castRingHom ℝ) * U.map (Int.castRingHom ℝ) = 1 := by
        rw [← Matrix.map_mul, hVU]
        simp
      simpa only [Matrix.mulVec_mulVec, hmapVU, Matrix.one_mulVec] using hVx
    · exact integerMatrix_mulVec_mem_integerVectors U
  · intro hreflect
    -- Only the reverse implication is needed to recover unimodularity.
    exact isUnit_det_of_reflects_integerVectors U (fun x hx ↦ (hreflect x).mp hx)



end
end Matrix

open scoped BigOperators Matrix

section
variable {m n : ℕ}

/-- A bad square integral minor has a column in its rational inverse that
is not the cast of an integer vector. -/
lemma Matrix.exists_nonintegral_rat_inv_col
    {k : ℕ}
    (C : Matrix (Fin k) (Fin k) ℤ)
    (hdet_ne_zero : C.det ≠ 0)
    (hdet_not_sign : C.det ∉ Set.range (SignType.cast : SignType → ℤ)) :
    ∃ j : Fin k,
      (fun i ↦ ((C.map (Int.castRingHom ℚ))⁻¹ i j)) ∉
        Set.range (fun z : Fin k → ℤ ↦ fun i ↦ (z i : ℚ)) := by
  by_contra hfrac
  push Not at hfrac
  choose z hz using hfrac
  let Z : Matrix (Fin k) (Fin k) ℤ := fun i j ↦ z j i
  have hInv :
      (C.map (Int.castRingHom ℚ))⁻¹ = Z.map (Int.castRingHom ℚ) := by
    -- Columnwise integrality of the inverse rebuilds it as the cast of an integral matrix.
    ext i j
    change ((C.map (Int.castRingHom ℚ))⁻¹) i j = (z j i : ℚ)
    exact (congrFun (hz j) i).symm
  have hdetQ_unit : IsUnit ((C.map (Int.castRingHom ℚ)).det) := by
    -- Over `ℚ`, a nonzero determinant is automatically a unit.
    rw [show (C.map (Int.castRingHom ℚ)).det = (C.det : ℚ) by
      simpa using (RingHom.map_det (Int.castRingHom ℚ) C).symm]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hdet_ne_zero)
  have hZdet_cast : (Z.map (Int.castRingHom ℚ)).det = (Z.det : ℚ) := by
    -- Determinants commute with the integer-to-rational cast.
    simpa using (RingHom.map_det (Int.castRingHom ℚ) Z).symm
  have hCdet_cast : (C.map (Int.castRingHom ℚ)).det = (C.det : ℚ) := by
    -- Determinants commute with the integer-to-rational cast.
    simpa using (RingHom.map_det (Int.castRingHom ℚ) C).symm
  have hprodQ :
      ((Z.det : ℚ) * (C.det : ℚ)) = 1 := by
    -- Taking determinants of the rebuilt inverse gives an integral determinant inverse.
    calc
      ((Z.det : ℚ) * (C.det : ℚ)) =
          ((Z.map (Int.castRingHom ℚ)).det * (C.map (Int.castRingHom ℚ)).det) := by
            rw [hZdet_cast, hCdet_cast]
      _ = ((C.map (Int.castRingHom ℚ))⁻¹.det * (C.map (Int.castRingHom ℚ)).det) := by
            rw [hInv]
      _ = 1 := Matrix.det_nonsing_inv_mul_det (C.map (Int.castRingHom ℚ)) hdetQ_unit
  have hprodZ : Z.det * C.det = 1 := by
    -- Integer-cast injectivity transports the determinant identity back to `ℤ`.
    apply Rat.intCast_injective
    simpa using hprodQ
  have hC_det_sign : C.det ∈ Set.range (SignType.cast : SignType → ℤ) := by
    -- An integer with an integral reciprocal must be `1` or `-1`.
    rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprodZ) with
      ⟨_, hCdet⟩ | ⟨_, hCdet⟩
    · exact ⟨1, by simpa using hCdet.symm⟩
    · exact ⟨-1, by simpa using hCdet.symm⟩
  exact hdet_not_sign hC_det_sign

end
