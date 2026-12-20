/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Algebra.Order.Round
public import ReasLib.LinearAlgebra.Matrix.GeneratedLattice
public import ReasLib.LinearAlgebra.Matrix.HadamardBound
public import ReasLib.Algebra.Module.ZLattice.ShortestVector
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Analysis.InnerProductSpace.GramSchmidt
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import ReasLib.Analysis.Normed.ClosedBall

/-!
# Reduced lattice bases

The reduction conditions bound the off-diagonal Gram–Schmidt coefficients
by one half and impose a norm comparison on adjacent vectors. In dimension
two, integer shears and swaps produce a reduced basis with the same
integer span. The module also gives angle bounds and a nonobtuse choice
of basis in this dimension.

In arbitrary finite dimension, the reduction inequalities control the
first basis vector in terms of a shortest nonzero lattice vector, bound
the integer coordinates of shortest vectors, and bound the product of
basis norms in terms of the determinant.
-/

open scoped Matrix

open InnerProductSpace Module
public section
universe u
noncomputable section
namespace ReasLib.Optimization.IntegerProgramming.BasisReduction
/-- The Gram-Schmidt coefficient of `B j` along the `k`th Gram-Schmidt vector of `B`. -/
@[expose] def gram_schmidt_coefficient {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (B : Basis (Fin n) ℝ E) (j k : Fin n) : ℝ :=
  ⟪B j, gramSchmidtBasis B k⟫_ℝ / ‖gramSchmidtBasis B k‖ ^ 2
/-- Every coefficient below the diagonal in the Gram-Schmidt expansion of `B` has absolute value at most `1 / 2`. -/
@[expose] def basis_reduction_condition_i {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (B : Basis (Fin n) ℝ E) : Prop :=
  ∀ ⦃j k : Fin n⦄, k < j → |gram_schmidt_coefficient B j k| ≤ (1 : ℝ) / 2
/-- Every adjacent pair of Gram-Schmidt vectors satisfies the comparison preventing another swap. -/
@[expose] def basis_reduction_condition_ii {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (B : Basis (Fin n) ℝ E) : Prop :=
  ∀ j : Fin (n - 1),
    let jCurrent : Fin n := ⟨j.1, Nat.lt_of_lt_pred j.2⟩
    let jNext : Fin n := ⟨j.1 + 1, Nat.succ_lt_of_lt_pred j.2⟩
    ‖gramSchmidtBasis B jCurrent‖ ≤
      ‖gramSchmidtBasis B jNext + (gram_schmidt_coefficient B jNext jCurrent) • gramSchmidtBasis B jCurrent‖
/-- A basis is reduced when it satisfies both basis-reduction conditions. -/
def IsReducedBasis {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (B : Basis (Fin n) ℝ E) : Prop :=
  basis_reduction_condition_i B ∧ basis_reduction_condition_ii B
namespace IsReducedBasis
/-- A reduced basis satisfies the size-reduction inequalities. -/
theorem condition_i {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Basis (Fin n) ℝ E} (hB : IsReducedBasis B) : basis_reduction_condition_i B := hB.1
/-- A reduced basis satisfies the adjacent-vector stopping criterion. -/
theorem condition_ii {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Basis (Fin n) ℝ E} (hB : IsReducedBasis B) : basis_reduction_condition_ii B := hB.2
end IsReducedBasis
/-- A basis is reduced exactly when it satisfies both basis-reduction conditions. -/
theorem isReducedBasis_iff {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Basis (Fin n) ℝ E} :
    IsReducedBasis B ↔ basis_reduction_condition_i B ∧ basis_reduction_condition_ii B := Iff.rfl

section

variable {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subtracting `q • B k` from `B j` decreases its `k`th Gram–Schmidt coefficient by `q`
when the Gram–Schmidt basis is unchanged. -/
lemma coefficient_sub_smul_self
    (B B' : Basis (Fin n) ℝ E) (j k : Fin n) (q : ℝ)
    (hgs : gramSchmidtBasis B = gramSchmidtBasis B')
    (hvec : B' j = B j - q • B k) :
    gram_schmidt_coefficient B' j k = gram_schmidt_coefficient B j k - q := by
  -- Rewrite to the original Gram-Schmidt vector, then divide the diagonal identity by its norm.
  have hgsk : gramSchmidtBasis B k = gramSchmidtBasis B' k :=
    congrArg (fun C : Basis (Fin n) ℝ E ↦ C k) hgs
  have hinner :
      ⟪B k, gramSchmidtBasis B k⟫_ℝ = ‖gramSchmidtBasis B k‖ ^ 2 := by
    rw [real_inner_comm, coe_gramSchmidtBasis]
    exact ReasLib.GramSchmidt.inner_basis_eq_norm_sq B k
  have hnorm : ‖gramSchmidtBasis B k‖ ^ 2 ≠ 0 := by
    apply pow_ne_zero
    exact norm_ne_zero_iff.mpr ((gramSchmidtBasis B).ne_zero k)
  rw [gram_schmidt_coefficient, gram_schmidt_coefficient, hvec, ← hgsk,
    inner_sub_left, inner_smul_left, hinner]
  simp only [starRingEnd_apply, star_trivial]
  rw [sub_div, mul_div_cancel_right₀ q hnorm]

/-- Subtracting a multiple of an input vector earlier than `l` leaves the `l`th
Gram–Schmidt coefficient unchanged when the Gram–Schmidt basis is unchanged. -/
lemma coefficient_sub_smul_of_lt
    (B B' : Basis (Fin n) ℝ E) (j k l : Fin n) (q : ℝ)
    (hkl : k < l)
    (hgs : gramSchmidtBasis B = gramSchmidtBasis B')
    (hvec : B' j = B j - q • B k) :
    gram_schmidt_coefficient B' j l = gram_schmidt_coefficient B j l := by
  -- The later Gram-Schmidt vector is orthogonal to the earlier input vector being subtracted.
  have hgsl : gramSchmidtBasis B l = gramSchmidtBasis B' l :=
    congrArg (fun C : Basis (Fin n) ℝ E ↦ C l) hgs
  have hbase : B k ∈ Submodule.span ℝ (B '' Set.Iio l) :=
    Submodule.subset_span ⟨k, hkl, rfl⟩
  have horth := ReasLib.GramSchmidt.gramSchmidtMemPrefixOrthogonal B l
  rw [Submodule.mem_orthogonal'] at horth
  have hzero : ⟪B k, gramSchmidtBasis B l⟫_ℝ = 0 := by
    rw [real_inner_comm, coe_gramSchmidtBasis]
    exact horth (B k) hbase
  rw [gram_schmidt_coefficient, gram_schmidt_coefficient, hvec, ← hgsl,
    inner_sub_left, inner_smul_left, hzero]
  simp

end

/-- Equality of one input vector and of the Gram–Schmidt bases preserves every coefficient
of that vector. -/
lemma coefficient_eq_of_apply_eq_of_gramSchmidtBasis_eq
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C C' : Basis (Fin n) ℝ E) (j k : Fin n)
    (hvec : C' j = C j) (hgs : gramSchmidtBasis C = gramSchmidtBasis C') :
    gram_schmidt_coefficient C' j k = gram_schmidt_coefficient C j k := by
  -- Rewrite the input vector and the relevant Gram-Schmidt vector to the original basis.
  have hgsk : gramSchmidtBasis C k = gramSchmidtBasis C' k :=
    congrArg (fun D : Basis (Fin n) ℝ E ↦ D k) hgs
  rw [gram_schmidt_coefficient, gram_schmidt_coefficient, hvec, ← hgsk]

/-- The first Gram–Schmidt vector of a plane basis `b` is `b 0`. -/
lemma gramSchmidtBasis_zero_eq
    (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    InnerProductSpace.gramSchmidtBasis b 0 = b 0 := by
  rw [InnerProductSpace.coe_gramSchmidtBasis]
  exact InnerProductSpace.gramSchmidt_bot (𝕜 := ℝ) (f := b)

/-- For a plane basis `b`, the Gram–Schmidt coefficient `μ₁₀` is the normalized inner product
`⟪b 0, b 1⟫_ℝ / ‖b 0‖ ^ 2`. -/
lemma gramSchmidtCoefficient_one_zero_eq
    (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    gram_schmidt_coefficient b 1 0 = ⟪b 0, b 1⟫_ℝ / ‖b 0‖ ^ 2 := by
  rw [gram_schmidt_coefficient, gramSchmidtBasis_zero_eq, real_inner_comm]

/-- The second vector of a plane basis is its second Gram–Schmidt vector plus the first basis
vector scaled by the sole off-diagonal Gram–Schmidt coefficient. -/
lemma basis_one_eq_gramSchmidt_add
    (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    b 1 = InnerProductSpace.gramSchmidtBasis b 1 + gram_schmidt_coefficient b 1 0 • b 0 := by
  have hIio : Finset.Iio (1 : Fin 2) = {0} := by
    decide
  have h_gs0 : InnerProductSpace.gramSchmidt ℝ (⇑b) 0 = b 0 := by
    exact InnerProductSpace.gramSchmidt_bot (𝕜 := ℝ) (f := b)
  have h_gs1 :
      b 1 =
        InnerProductSpace.gramSchmidt ℝ (⇑b) 1 +
          gram_schmidt_coefficient b 1 0 • b 0 := by
    calc
      b 1 = InnerProductSpace.gramSchmidt ℝ (⇑b) 1 +
            (⟪InnerProductSpace.gramSchmidt ℝ (⇑b) 0, b 1⟫_ℝ /
                ‖InnerProductSpace.gramSchmidt ℝ (⇑b) 0‖ ^ 2) •
              InnerProductSpace.gramSchmidt ℝ (⇑b) 0 := by
            have hdecomp := InnerProductSpace.gramSchmidt_def'' (𝕜 := ℝ) (f := b) (n := 1)
            rw [hIio, Finset.sum_singleton] at hdecomp
            exact hdecomp
      _ = InnerProductSpace.gramSchmidt ℝ (⇑b) 1 +
            gram_schmidt_coefficient b 1 0 • b 0 := by
            rw [gramSchmidtCoefficient_one_zero_eq, h_gs0]
  rw [InnerProductSpace.coe_gramSchmidtBasis]
  exact h_gs1

namespace IsReducedBasis

/-- For a reduced plane basis, twice the absolute inner product is at most the squared norm of
the first vector, and the first vector has norm at most that of the second. -/
lemma inner_norm_bounds
    {b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))}
    (hb : IsReducedBasis b) :
    |2 * ⟪b 0, b 1⟫_ℝ| ≤ ‖b 0‖ ^ 2 ∧ ‖b 0‖ ≤ ‖b 1‖ := by
  have h_coeff :
      |gram_schmidt_coefficient b 1 0| ≤ (1 : ℝ) / 2 :=
    hb.condition_i (j := 1) (k := 0) (by decide)
  have h_norm_sq_pos : 0 < ‖b 0‖ ^ 2 := by
    have h_norm_pos : 0 < ‖b 0‖ := norm_pos_iff.mpr (b.ne_zero 0)
    nlinarith
  have h_coeff' :
      |⟪b 0, b 1⟫_ℝ / ‖b 0‖ ^ 2| ≤ (1 : ℝ) / 2 := by
    -- Normalize the unique `j = 1`, `k = 0` Gram-Schmidt coefficient.
    rw [gramSchmidtCoefficient_one_zero_eq] at h_coeff
    exact h_coeff
  have h_abs_inner : |⟪b 0, b 1⟫_ℝ| ≤ ‖b 0‖ ^ 2 / 2 := by
    have h_mul :
        |⟪b 0, b 1⟫_ℝ / ‖b 0‖ ^ 2| * (‖b 0‖ ^ 2) ≤
          ((1 : ℝ) / 2) * (‖b 0‖ ^ 2) :=
      mul_le_mul_of_nonneg_right h_coeff' (le_of_lt h_norm_sq_pos)
    -- Clear the positive denominator to recover a bound on the inner product itself.
    have h_cancel :
        |⟪b 0, b 1⟫_ℝ / ‖b 0‖ ^ 2| * (‖b 0‖ ^ 2) = |⟪b 0, b 1⟫_ℝ| := by
      rw [abs_div, abs_of_pos h_norm_sq_pos, div_eq_mul_inv, mul_assoc,
        inv_mul_cancel₀ h_norm_sq_pos.ne', mul_one]
    rw [h_cancel] at h_mul
    nlinarith
  have h_abs :
      |2 * ⟪b 0, b 1⟫_ℝ| ≤ ‖b 0‖ ^ 2 := by
    have : 2 * |⟪b 0, b 1⟫_ℝ| ≤ ‖b 0‖ ^ 2 := by
      nlinarith
    simpa [abs_mul] using this
  have h_step2 :
      ‖b 0‖ ≤ ‖b 1‖ := by
    have h_raw := hb.condition_ii 0
    -- Rewrite the unique Step 2 inequality in dimension `2` back to `‖b 0‖ ≤ ‖b 1‖`.
    dsimp at h_raw
    rw [gramSchmidtBasis_zero_eq,
      ← basis_one_eq_gramSchmidt_add] at h_raw
    exact h_raw
  exact ⟨h_abs, h_step2⟩

/-- The vectors of a reduced plane basis meet at an angle between `60°` and `120°`, as expressed
by the two-sided inner-product bound. -/
theorem angle_bounds
    {b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))}
    (hb : IsReducedBasis b) :
    -‖b 0‖ * ‖b 1‖ ≤ 2 * ⟪b 0, b 1⟫_ℝ ∧
      2 * ⟪b 0, b 1⟫_ℝ ≤ ‖b 0‖ * ‖b 1‖ := by
  obtain ⟨h_abs, h_norm⟩ := inner_norm_bounds hb
  have h_prod : |2 * ⟪b 0, b 1⟫_ℝ| ≤ ‖b 0‖ * ‖b 1‖ := by
    -- Compare the norm square bound with the product bound using the reduced-basis norm order.
    have h_mul : ‖b 0‖ ^ 2 ≤ ‖b 0‖ * ‖b 1‖ := by
      nlinarith [norm_nonneg (b 0), norm_nonneg (b 1), h_norm]
    exact le_trans h_abs h_mul
  have h_prod' := abs_le.mp h_prod
  exact ⟨by nlinarith [h_prod'.1], by nlinarith [h_prod'.2]⟩

/-- A reduced plane basis has a basis of the same integer span with angle in the closed interval
from `60°` to `90°`. Negating the second vector when its inner product with the first is
negative gives the stated inner-product bounds. -/
theorem exists_same_span_basis_with_nonobtuse_angle_bounds
    {b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))}
    (hb : IsReducedBasis b) :
    ∃ b' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range b') ∧
      0 ≤ ⟪b' 0, b' 1⟫_ℝ ∧
      2 * ⟪b' 0, b' 1⟫_ℝ ≤ ‖b' 0‖ * ‖b' 1‖ := by
  obtain ⟨h_left, h_right⟩ := angle_bounds hb
  by_cases h_nonneg : 0 ≤ ⟪b 0, b 1⟫_ℝ
  · -- If the angle is already nonobtuse, keep the original reduced basis.
    exact ⟨b, rfl, h_nonneg, h_right⟩
  · let s : Fin 2 → ℝ := ![1, -1]
    have hs : ∀ i : Fin 2, IsUnit (s i) := by
      intro i
      fin_cases i <;> simp [s]
    let b' := b.isUnitSMul hs
    have hb0 : b' 0 = b 0 := by
      simp [b', s, Module.Basis.isUnitSMul_apply]
    have hb1 : b' 1 = -b 1 := by
      simp [b', s, Module.Basis.isUnitSMul_apply]
    have h_span :
        Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range b') := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro x ⟨i, rfl⟩
        fin_cases i
        · simpa [hb0] using
            (Submodule.subset_span ⟨0, rfl⟩ :
              b' 0 ∈ Submodule.span ℤ (Set.range b'))
        · have hx : -(b' 1) ∈ Submodule.span ℤ (Set.range b') := by
            exact Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)
          simpa [hb1] using hx
      · apply Submodule.span_le.mpr
        rintro x ⟨i, rfl⟩
        fin_cases i
        · simpa [hb0] using
            (Submodule.subset_span ⟨0, rfl⟩ :
              b 0 ∈ Submodule.span ℤ (Set.range b))
        · have hx : -(b 1) ∈ Submodule.span ℤ (Set.range b) := by
            exact Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)
          simpa [hb1] using hx
    have h_inner_nonneg : 0 ≤ ⟪b' 0, b' 1⟫_ℝ := by
      -- Negating the second vector flips the sign of the inner product.
      rw [hb0, hb1, inner_neg_right]
      linarith
    have h_bound : 2 * ⟪b' 0, b' 1⟫_ℝ ≤ ‖b' 0‖ * ‖b' 1‖ := by
      -- Reuse the lower angle bound after the sign flip.
      rw [hb0, hb1, inner_neg_right, norm_neg]
      nlinarith
    exact ⟨b', h_span, h_inner_nonneg, h_bound⟩

end IsReducedBasis

/-- A subset of the integer span of a plane basis meets each closed ball centered at zero
in finitely many points. -/
lemma finite_closedBall_inter_of_subset_integerSpan
    (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    {S : Set (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    (hS : S ⊆ Submodule.span ℤ (Set.range b)) :
    Set.Finite (Metric.closedBall 0 r ∩ S) := by
  have h_lattice_slice :
      Set.Finite
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩
          (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 2)))) := by
    simpa using
      (ZSpan.setFinite_inter b
        (Metric.isBounded_closedBall :
          Bornology.IsBounded
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)))
  exact h_lattice_slice.subset (fun x hx ↦ ⟨hx.1, hS hx.2⟩)

/-- The real shear matrix `!![1, -(m : ℝ); 0, 1]` has determinant one and hence unit determinant. -/
lemma shearMatrix_isUnit_det (m : ℤ) :
    IsUnit ((!![1, -(m : ℝ); 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det) := by
  simp [Matrix.det_fin_two]

end ReasLib.Optimization.IntegerProgramming.BasisReduction

namespace Module.Basis

/-- The integral shear of a plane basis fixes its first vector and subtracts `m` times the first
vector from the second. -/
@[expose] def shearFinTwo
    (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (m : ℤ) :
    Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  b.map (((!![1, -(m : ℝ); 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).toLinearEquiv b
    (ReasLib.Optimization.IntegerProgramming.BasisReduction.shearMatrix_isUnit_det m)))

/-- The integral shear leaves the first vector of the plane basis unchanged. -/
lemma shearFinTwo_zero
    (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (m : ℤ) :
    shearFinTwo b m 0 = b 0 := by
  simp [shearFinTwo, Matrix.toLinearEquiv_apply, Matrix.toLin_self]

/-- The integral shear replaces `b 1` by `b 1 - (m : ℝ) • b 0`. -/
lemma shearFinTwo_one
    (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (m : ℤ) :
    shearFinTwo b m 1 = b 1 - (m : ℝ) • b 0 := by
  simp [shearFinTwo, Matrix.toLinearEquiv_apply, Matrix.toLin_self, sub_eq_add_neg, add_comm]

/-- The integral shear preserves the integer span of a plane basis. -/
lemma span_shearFinTwo_eq
    (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (m : ℤ) :
    Submodule.span ℤ (Set.range (shearFinTwo b m)) = Submodule.span ℤ (Set.range b) := by
  have h0 : shearFinTwo b m 0 = b 0 := shearFinTwo_zero b m
  have h1 : shearFinTwo b m 1 = b 1 - m • b 0 := by
    simpa [Int.cast_smul_eq_zsmul] using shearFinTwo_one b m
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    fin_cases i
    · simpa [h0] using
        (Submodule.subset_span ⟨0, rfl⟩ :
          b 0 ∈ Submodule.span ℤ (Set.range b))
    · simpa [h1] using
        (Submodule.sub_mem _
          (Submodule.subset_span ⟨1, rfl⟩)
          (Submodule.smul_mem _ m (Submodule.subset_span ⟨0, rfl⟩)) :
            b 1 - m • b 0 ∈ Submodule.span ℤ (Set.range b))
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    fin_cases i
    · simpa [h0] using
        (Submodule.subset_span ⟨0, rfl⟩ :
          shearFinTwo b m 0 ∈ Submodule.span ℤ (Set.range (shearFinTwo b m)))
    · have hx :
          shearFinTwo b m 1 + m • shearFinTwo b m 0 ∈
            Submodule.span ℤ (Set.range (shearFinTwo b m)) := by
        exact Submodule.add_mem _
          (Submodule.subset_span ⟨1, rfl⟩)
          (Submodule.smul_mem _ m (Submodule.subset_span ⟨0, rfl⟩))
      have hx' : b 1 ∈ Submodule.span ℤ (Set.range (shearFinTwo b m)) := by
        simpa [h0, h1] using hx
      simpa using hx'

end Module.Basis

namespace ReasLib.Optimization.IntegerProgramming.BasisReduction

/-- A plane basis satisfies the adjacent-vector stopping criterion when its first vector has
norm at most that of its second vector. -/
lemma condition_ii_of_norm_le
    {b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))}
    (h_norm : ‖b 0‖ ≤ ‖b 1‖) :
    basis_reduction_condition_ii b := by
  intro j
  fin_cases j
  dsimp
  -- Rewrite the unique Step 2 inequality back to the ambient norm comparison.
  rw [gramSchmidtBasis_zero_eq,
    ← basis_one_eq_gramSchmidt_add]
  exact h_norm

/-- Shearing a plane basis by the nearest integer to its off-diagonal Gram–Schmidt coefficient
enforces the size-reduction inequality. -/
lemma condition_i_shearFinTwo_round
    {b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))}
    (h_norm_sq_pos : 0 < ‖b 0‖ ^ 2) :
    basis_reduction_condition_i
      (Basis.shearFinTwo b (round (⟪b 0, b 1⟫_ℝ / ‖b 0‖ ^ 2))) := by
  let m : ℤ := round (⟪b 0, b 1⟫_ℝ / ‖b 0‖ ^ 2)
  have hbShear0 : Basis.shearFinTwo b m 0 = b 0 := Basis.shearFinTwo_zero b m
  have hbShear1 : Basis.shearFinTwo b m 1 = b 1 - (m : ℝ) • b 0 := Basis.shearFinTwo_one b m
  have h_conditionI_coeff :
      |gram_schmidt_coefficient (Basis.shearFinTwo b m) 1 0| ≤ (1 : ℝ) / 2 := by
    have h_coeff0 :
        gram_schmidt_coefficient (Basis.shearFinTwo b m) 1 0 =
          ⟪Basis.shearFinTwo b m 0, Basis.shearFinTwo b m 1⟫_ℝ / ‖Basis.shearFinTwo b m 0‖ ^ 2 := by
      rw [gramSchmidtCoefficient_one_zero_eq]
    have h_coeff :
        gram_schmidt_coefficient (Basis.shearFinTwo b m) 1 0 =
          (⟪b 0, b 1⟫_ℝ / ‖b 0‖ ^ 2) - m := by
      calc
        gram_schmidt_coefficient (Basis.shearFinTwo b m) 1 0
            = ⟪Basis.shearFinTwo b m 0, Basis.shearFinTwo b m 1⟫_ℝ / ‖Basis.shearFinTwo b m 0‖ ^ 2 := h_coeff0
        _ = (⟪b 0, b 1⟫_ℝ - (m : ℝ) * ‖b 0‖ ^ 2) / ‖b 0‖ ^ 2 := by
              rw [hbShear0, hbShear1, inner_sub_right, inner_smul_right,
                real_inner_self_eq_norm_sq]
        _ = ⟪b 0, b 1⟫_ℝ / ‖b 0‖ ^ 2 - (m : ℝ) := by
              rw [sub_div, mul_div_assoc, div_self h_norm_sq_pos.ne', mul_one]
        _ = (⟪b 0, b 1⟫_ℝ / ‖b 0‖ ^ 2) - m := by
              rfl
    -- The shear parameter is the nearest integer to the unique size-reduction coefficient.
    rw [h_coeff]
    simpa [m] using (abs_sub_round (⟪b 0, b 1⟫_ℝ / ‖b 0‖ ^ 2))
  intro j k hj
  fin_cases j
  · simp at hj
  · fin_cases k
    · exact h_conditionI_coeff
    · simp at hj

/-- The integer span of a plane basis `b₀` has a reduced basis. The construction minimizes
the norm of the first vector among bases with that span and applies a nearest-integer shear. -/
theorem exists_reduced_basis_same_span
    (b₀ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      Submodule.span ℤ (Set.range b₀) = Submodule.span ℤ (Set.range b) ∧
      IsReducedBasis b := by
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ (Set.range b₀)
  let firstBasisVectors : Set (EuclideanSpace ℝ (Fin 2)) :=
    {u | ∃ b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      Submodule.span ℤ (Set.range b) = L ∧ b 0 = u}
  let slice : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall 0 ‖b₀ 0‖ ∩ firstBasisVectors
  have h_first_subset :
      firstBasisVectors ⊆ (L : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro u hu
    rcases hu with ⟨b, hb_span, hb0⟩
    rw [← hb0, ← hb_span]
    exact Submodule.subset_span ⟨0, rfl⟩
  have h_slice_nonempty : slice.Nonempty := by
    refine ⟨b₀ 0, ?_⟩
    refine ⟨?_, ⟨b₀, rfl, rfl⟩⟩
    simp [Metric.mem_closedBall, dist_zero_right]
  have h_slice_finite : Set.Finite slice := by
    exact finite_closedBall_inter_of_subset_integerSpan b₀ h_first_subset
  obtain ⟨u, hu_slice, hu_min⟩ :=
    Set.exists_min_image slice (fun v ↦ ‖v‖) h_slice_finite h_slice_nonempty
  rcases hu_slice.2 with ⟨b, hb_span, hb₀⟩
  have hu_global : ∀ v ∈ firstBasisVectors, ‖u‖ ≤ ‖v‖ :=
    Set.norm_le_of_min_on_closedBall_inter hu_slice hu_min
  have h_norm_sq_pos : 0 < ‖b 0‖ ^ 2 := by
    have h_norm_pos : 0 < ‖b 0‖ := norm_pos_iff.mpr (b.ne_zero 0)
    nlinarith
  let m : ℤ := round (⟪b 0, b 1⟫_ℝ / ‖b 0‖ ^ 2)
  let bShear : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := Basis.shearFinTwo b m
  have hbShear0 : bShear 0 = b 0 := Basis.shearFinTwo_zero b m
  have h_span_bShear :
      Submodule.span ℤ (Set.range bShear) = L := by
    rw [← hb_span, Basis.span_shearFinTwo_eq b m]
  have hbShear1_first : bShear 1 ∈ firstBasisVectors := by
    -- Swapping the sheared lattice basis makes `bShear 1` into a first basis vector of `L`.
    refine ⟨bShear.reindex (Equiv.swap 0 1), ?_, ?_⟩
    · simpa [Module.Basis.range_reindex] using h_span_bShear
    · simp
  have h_norm_order : ‖bShear 0‖ ≤ ‖bShear 1‖ := by
    -- The global first-vector minimizer bounds the swapped sheared first vector as well.
    have hmin := hu_global (bShear 1) hbShear1_first
    rw [hbShear0, hb₀]
    exact hmin
  have h_conditionI : basis_reduction_condition_i bShear := by
    simpa [bShear, m] using condition_i_shearFinTwo_round h_norm_sq_pos
  have h_conditionII : basis_reduction_condition_ii bShear :=
    condition_ii_of_norm_le h_norm_order
  have hReduced : IsReducedBasis bShear :=
    isReducedBasis_iff.mpr ⟨h_conditionI, h_conditionII⟩
  exact ⟨bShear, h_span_bShear.symm, hReduced⟩

/-- The Euclidean transport of the lattice generated by a nonsingular real plane basis matrix
has a reduced basis with the same integer span. -/
theorem exists_reduced_basis_of_matrix
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : IsUnit B.det) :
    ∃ b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      (EuclideanSpace.equiv (Fin 2) ℝ).symm '' matrix_generated_lattice B =
        Submodule.span ℤ (Set.range b) ∧
      IsReducedBasis b := by
  obtain ⟨b, hspan, hb⟩ := exists_reduced_basis_same_span (euclideanBasisOfMatrix B hB)
  refine ⟨b, ?_, hb⟩
  rw [image_matrix_generated_lattice_eq_span_euclideanBasisOfMatrix B hB, hspan]

/-- The Euclidean transport of the lattice generated by a nonsingular real plane basis matrix
has a basis with angle in the closed interval from `60°` to `90°`, expressed by the two
inner-product bounds. It is obtained by sign adjustment of a reduced basis. -/
theorem exists_basis_with_nonobtuse_angle_bounds_of_matrix
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : IsUnit B.det) :
    ∃ b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      (EuclideanSpace.equiv (Fin 2) ℝ).symm '' matrix_generated_lattice B =
        Submodule.span ℤ (Set.range b) ∧
      0 ≤ ⟪b 0, b 1⟫_ℝ ∧
      2 * ⟪b 0, b 1⟫_ℝ ≤ ‖b 0‖ * ‖b 1‖ := by
  obtain ⟨b, hb_lattice, hb_reduced⟩ := exists_reduced_basis_of_matrix B hB
  obtain ⟨b', hb_span, h_nonneg, h_bound⟩ :=
    IsReducedBasis.exists_same_span_basis_with_nonobtuse_angle_bounds hb_reduced
  have hb_span_set :
      (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 2))) =
        Submodule.span ℤ (Set.range b') := by
    simpa using congrArg (fun S : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) ↦
      (S : Set (EuclideanSpace ℝ (Fin 2)))) hb_span
  exact ⟨b', hb_lattice.trans hb_span_set, h_nonneg, h_bound⟩

section

open scoped BigOperators

variable {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonzero vector in `b.integerSpan` admits integer coordinates with a
last nonzero coefficient. -/
private lemma exists_last_nonzero_integer_coeff
    (b : Basis (Fin n) ℝ E) {u : E}
    (hu : u ∈ b.integerSpan)
    (hu_ne : u ≠ 0) :
    ∃ coeff : Fin n → ℤ, ∃ j : Fin n,
      (∑ i, (coeff i : ℝ) • b i) = u ∧
      coeff j ≠ 0 ∧
      ∀ i : Fin n, j < i → coeff i = 0 := by
  obtain ⟨coeff, hcoeff⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (by
      simpa [Module.Basis.integerSpan] using hu)
  have hcoeff_real : (∑ i, (coeff i : ℝ) • b i) = u := by
    simpa [← Int.cast_smul_eq_zsmul ℝ] using hcoeff
  let support : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ coeff i ≠ 0
  have hsupport_nonempty : support.Nonempty := by
    by_contra hsupport
    have hsupport_eq : support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsupport
    have hcoeff_zero : ∀ i : Fin n, coeff i = 0 := by
      intro i
      have hi_not_mem : i ∉ support := by
        simp [hsupport_eq]
      have hi_zero : coeff i = 0 := by
        simpa [support] using hi_not_mem
      exact hi_zero
    have hu_zero : u = 0 := by
      calc
        u = ∑ i, (coeff i : ℝ) • b i := hcoeff_real.symm
        _ = 0 := by
          simp [hcoeff_zero]
    exact hu_ne hu_zero
  let j : Fin n := support.max' hsupport_nonempty
  have hj_mem : j ∈ support := Finset.max'_mem support hsupport_nonempty
  have hcoeffj : coeff j ≠ 0 := by
    simpa [support] using (Finset.mem_filter.mp hj_mem).2
  refine ⟨coeff, j, hcoeff_real, hcoeffj, ?_⟩
  intro i hji
  by_contra hi_ne
  have hi_mem : i ∈ support := by
    simp [support, hi_ne]
  have hi_le : i ≤ j := Finset.le_max' support i hi_mem
  exact (not_le_of_gt hji) hi_le

/-- The last nonzero lattice coefficient forces the vector norm to
dominate the corresponding Gram-Schmidt length. -/
private lemma gramSchmidt_norm_sq_le_of_last_nonzero_integer_coeff
    (b : Basis (Fin n) ℝ E) {u : E}
    (coeff : Fin n → ℤ) (j : Fin n)
    (hu : (∑ i, (coeff i : ℝ) • b i) = u)
    (hcoeffj : coeff j ≠ 0)
    (hupper : ∀ i : Fin n, j < i → coeff i = 0) :
    ‖gramSchmidt ℝ b j‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  let e : Fin n → E := gramSchmidtNormed ℝ b
  have he_orth : Orthonormal ℝ e := gramSchmidtNormed_orthonormal (𝕜 := ℝ) b.linearIndependent
  have hg_ne : gramSchmidt ℝ b j ≠ 0 := by
    exact InnerProductSpace.gramSchmidt_ne_zero (𝕜 := ℝ) (f := b) j b.linearIndependent
  have hnorm_ne : ‖gramSchmidt ℝ b j‖ ≠ 0 := norm_ne_zero_iff.mpr hg_ne
  -- Bessel's inequality on the singleton `{j}` reduces the problem to computing one coefficient.
  have hcoord_bound : ‖⟪e j, u⟫_ℝ‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    simpa using (he_orth.sum_inner_products_le (x := u) (s := ({j} : Finset (Fin n))))
  have hcoord :
      ⟪e j, u⟫_ℝ = (coeff j : ℝ) * ‖gramSchmidt ℝ b j‖ := by
    -- All coefficients above `j` vanish by construction, and all coefficients below `j`
    -- are orthogonal to the normalized `j`-th Gram-Schmidt direction.
    rw [← hu, inner_sum, Finset.sum_eq_single j]
    · calc
        ⟪e j, (coeff j : ℝ) • b j⟫_ℝ
            = ⟪gramSchmidtNormed ℝ b j, (coeff j : ℝ) • b j⟫_ℝ := by
              rfl
        _ = (‖gramSchmidt ℝ b j‖ : ℝ)⁻¹ *
                ⟪gramSchmidt ℝ b j, (coeff j : ℝ) • b j⟫_ℝ := by
              simp [gramSchmidtNormed, inner_smul_left]
        _ = (‖gramSchmidt ℝ b j‖ : ℝ)⁻¹ * ((coeff j : ℝ) *
              ⟪gramSchmidt ℝ b j, b j⟫_ℝ) := by
              rw [inner_smul_right]
        _ = (‖gramSchmidt ℝ b j‖ : ℝ)⁻¹ * (coeff j : ℝ) * ‖gramSchmidt ℝ b j‖ ^ 2 := by
              rw [ReasLib.GramSchmidt.inner_basis_eq_norm_sq b j]
              ring
        _ = (coeff j : ℝ) * ‖gramSchmidt ℝ b j‖ := by
              field_simp [hnorm_ne]
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with hij_lt | hij_gt
      · have htri : ⟪gramSchmidt ℝ b j, b i⟫_ℝ = 0 := gramSchmidt_inv_triangular ℝ b hij_lt
        have hinner : ⟪e j, b i⟫_ℝ = 0 := by
          change ⟪gramSchmidtNormed ℝ b j, b i⟫_ℝ = 0
          rw [gramSchmidtNormed, inner_smul_left, htri]
          ring
        rw [inner_smul_right, hinner]
        ring
      · have hcoeffi : coeff i = 0 := hupper i hij_gt
        rw [inner_smul_right, hcoeffi]
        ring
    · intro hj_not_mem
      exact (hj_not_mem (Finset.mem_univ j)).elim
  have hcoeff_norm : (1 : ℝ) ≤ ‖(coeff j : ℝ)‖ := by
    have hcoeff_natAbs_pos : 0 < Int.natAbs (coeff j) := Int.natAbs_pos.mpr hcoeffj
    have hcoeff_natAbs_ge : 1 ≤ Int.natAbs (coeff j) := Nat.succ_le_of_lt hcoeff_natAbs_pos
    have hcoeff_cast : (1 : ℝ) ≤ (Int.natAbs (coeff j) : ℝ) := by
      exact_mod_cast hcoeff_natAbs_ge
    simpa [Int.norm_cast_real, Nat.cast_natAbs] using hcoeff_cast
  have hcoeff_norm_sq : (1 : ℝ) ≤ ‖(coeff j : ℝ)‖ ^ 2 := by
    have hcoeff_norm_nonneg : 0 ≤ ‖(coeff j : ℝ)‖ := norm_nonneg _
    nlinarith
  have hgs_coord :
      ‖gramSchmidt ℝ b j‖ ^ 2 ≤ ‖⟪e j, u⟫_ℝ‖ ^ 2 := by
    rw [hcoord, norm_mul, norm_norm, pow_two]
    have hgs_nonneg : 0 ≤ ‖gramSchmidt ℝ b j‖ := norm_nonneg _
    nlinarith
  exact le_trans hgs_coord hcoord_bound

/-- In a reduced basis, half the squared norm of each Gram–Schmidt vector with a successor
is at most the squared norm of its successor. -/
lemma IsReducedBasis.half_gramSchmidt_norm_sq_le_next
    (b : Basis (Fin n) ℝ E)
    (h_reduced : IsReducedBasis b)
    (j : Fin (n - 1)) :
    let i : Fin n := ⟨j.1, Nat.lt_of_lt_pred j.2⟩
    let i' : Fin n := ⟨j.1 + 1, Nat.succ_lt_of_lt_pred j.2⟩
    ((1 : ℝ) / 2) * ‖gramSchmidtBasis b i‖ ^ 2 ≤ ‖gramSchmidtBasis b i'‖ ^ 2 := by
  simp only [coe_gramSchmidtBasis]
  let i : Fin n := ⟨j.1, Nat.lt_of_lt_pred j.2⟩
  let i' : Fin n := ⟨j.1 + 1, Nat.succ_lt_of_lt_pred j.2⟩
  have hii' : i < i' := by
    simp [i, i']
  have hstep :
      ‖gramSchmidt ℝ b i‖ ≤
        ‖gramSchmidt ℝ b i' + (gram_schmidt_coefficient b i' i) • gramSchmidt ℝ b i‖ := by
    simpa [basis_reduction_condition_ii, i, i', coe_gramSchmidtBasis] using
      (h_reduced.condition_ii j)
  have hstep_sq :
      ‖gramSchmidt ℝ b i‖ ^ 2 ≤
        ‖gramSchmidt ℝ b i' + (gram_schmidt_coefficient b i' i) • gramSchmidt ℝ b i‖ ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hstep
  have hmu :
      |gram_schmidt_coefficient b i' i| ≤ (1 : ℝ) / 2 :=
    h_reduced.condition_i hii'
  have hmu_left :
      -(1 / 2 : ℝ) ≤ gram_schmidt_coefficient b i' i := by
    exact (abs_le.mp hmu).1
  have hmu_right :
      gram_schmidt_coefficient b i' i ≤ (1 : ℝ) / 2 := by
    exact (abs_le.mp hmu).2
  have hmu_sq :
      (gram_schmidt_coefficient b i' i) ^ 2 ≤ (1 : ℝ) / 4 := by
    nlinarith
  have horth :
      ⟪gramSchmidt ℝ b i', (gram_schmidt_coefficient b i' i) • gramSchmidt ℝ b i⟫_ℝ = 0 := by
    simp [inner_smul_right, gramSchmidt_orthogonal ℝ b hii'.ne']
  have hnorm_add :
      ‖gramSchmidt ℝ b i' + (gram_schmidt_coefficient b i' i) • gramSchmidt ℝ b i‖ ^ 2 =
        ‖gramSchmidt ℝ b i'‖ ^ 2 +
          ‖(gram_schmidt_coefficient b i' i) • gramSchmidt ℝ b i‖ ^ 2 := by
    simpa [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hnorm_smul :
      ‖(gram_schmidt_coefficient b i' i) • gramSchmidt ℝ b i‖ ^ 2 =
        (gram_schmidt_coefficient b i' i) ^ 2 * ‖gramSchmidt ℝ b i‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, pow_two]
    calc
      (|gram_schmidt_coefficient b i' i| * ‖gramSchmidt ℝ b i‖) *
          (|gram_schmidt_coefficient b i' i| * ‖gramSchmidt ℝ b i‖)
          = |gram_schmidt_coefficient b i' i| ^ 2 * ‖gramSchmidt ℝ b i‖ ^ 2 := by
              ring
      _ = (gram_schmidt_coefficient b i' i) ^ 2 * ‖gramSchmidt ℝ b i‖ ^ 2 := by
              rw [sq_abs]
  nlinarith [hstep_sq, hmu_sq, hnorm_add, hnorm_smul]

/-- In a reduced basis, the squared norm of the first vector is at most `2^j.val` times
the squared norm of the Gram–Schmidt vector at index `j`. -/
lemma IsReducedBasis.first_norm_sq_le_pow_two_mul_gramSchmidt
    (hn : 0 < n)
    (b : Basis (Fin n) ℝ E)
    (h_reduced : IsReducedBasis b)
    (j : Fin n) :
    ‖b ⟨0, hn⟩‖ ^ 2 ≤ (2 : ℝ) ^ j.1 * ‖gramSchmidt ℝ b j‖ ^ 2 := by
  let b0 : Fin n := ⟨0, hn⟩
  have hbase :
      ‖b b0‖ ^ 2 ≤ (2 : ℝ) ^ 0 * ‖gramSchmidt ℝ b b0‖ ^ 2 := by
    -- The first Gram-Schmidt vector is just the first basis vector.
    have hgs0 : gramSchmidt ℝ b b0 = b b0 := by
      have hIio : Finset.Iio b0 = ∅ := by
        ext i
        simp [b0, Fin.lt_def]
      rw [gramSchmidt_def ℝ b b0, hIio, Finset.sum_empty, sub_zero]
    simp [b0, hgs0]
  have hbound :
      ∀ k (hk : k < n),
        ‖b b0‖ ^ 2 ≤ (2 : ℝ) ^ k * ‖gramSchmidt ℝ b ⟨k, hk⟩‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
        intro hk
        simpa [b0] using hbase
    | succ k ih =>
        intro hk
        have hk_prev : k < n := Nat.lt_of_succ_lt hk
        have hk_pred : k < n - 1 := Nat.lt_pred_iff.mpr hk
        let jk : Fin (n - 1) := ⟨k, hk_pred⟩
        have hadj :
            ‖gramSchmidt ℝ b ⟨k, hk_prev⟩‖ ^ 2 ≤
              2 * ‖gramSchmidt ℝ b ⟨k + 1, hk⟩‖ ^ 2 := by
          have hhalf := IsReducedBasis.half_gramSchmidt_norm_sq_le_next b h_reduced jk
          dsimp [jk] at hhalf
          simp only [coe_gramSchmidtBasis] at hhalf
          linarith only [hhalf]
        have hpow_nonneg : 0 ≤ (2 : ℝ) ^ k := by
          positivity
        calc
          ‖b b0‖ ^ 2 ≤ (2 : ℝ) ^ k * ‖gramSchmidt ℝ b ⟨k, hk_prev⟩‖ ^ 2 := ih hk_prev
          _ ≤ (2 : ℝ) ^ k * (2 * ‖gramSchmidt ℝ b ⟨k + 1, hk⟩‖ ^ 2) := by
            exact mul_le_mul_of_nonneg_left hadj hpow_nonneg
          _ = (2 : ℝ) ^ (k + 1) * ‖gramSchmidt ℝ b ⟨k + 1, hk⟩‖ ^ 2 := by
            ring
  simpa using hbound j.1 j.2

/-- The first vector of a reduced basis of positive size `n` has norm at most
`2^((n - 1)/2)` times the norm of a shortest nonzero vector in its integer span. -/
theorem IsReducedBasis.first_norm_le_shortest
    (hn : 0 < n)
    (b : Basis (Fin n) ℝ E)
    (h_reduced : IsReducedBasis b)
    (u : E)
    (hu_shortest : b.integerSpan.IsShortestNonzeroVector u) :
    ‖b ⟨0, hn⟩‖ ≤ Real.rpow 2 (((n - 1 : ℕ) : ℝ) / 2) * ‖u‖ := by
  -- Compare the first basis vector with the Gram-Schmidt vector at the last nonzero lattice
  -- coefficient of `u`, then enlarge the exponent from that index to `n - 1`.
  obtain ⟨coeff, j, hu_repr, hcoeffj, hupper⟩ :=
    exists_last_nonzero_integer_coeff b hu_shortest.mem hu_shortest.ne_zero
  have hfirst :
      ‖b ⟨0, hn⟩‖ ^ 2 ≤ (2 : ℝ) ^ j.1 * ‖gramSchmidt ℝ b j‖ ^ 2 :=
    IsReducedBasis.first_norm_sq_le_pow_two_mul_gramSchmidt hn b h_reduced j
  have hlast :
      ‖gramSchmidt ℝ b j‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    gramSchmidt_norm_sq_le_of_last_nonzero_integer_coeff b coeff j hu_repr hcoeffj hupper
  have hj_le : j.1 ≤ n - 1 := Nat.le_pred_of_lt j.2
  have hpow_le : (2 : ℝ) ^ j.1 ≤ (2 : ℝ) ^ (n - 1) := by
    exact pow_le_pow_right₀ (by norm_num) hj_le
  have hu_sq_nonneg : 0 ≤ ‖u‖ ^ 2 := by
    positivity
  have hsq :
      ‖b ⟨0, hn⟩‖ ^ 2 ≤ (2 : ℝ) ^ (n - 1) * ‖u‖ ^ 2 := by
    calc
      ‖b ⟨0, hn⟩‖ ^ 2 ≤ (2 : ℝ) ^ j.1 * ‖gramSchmidt ℝ b j‖ ^ 2 := hfirst
      _ ≤ (2 : ℝ) ^ j.1 * ‖u‖ ^ 2 := by
        have hpowj_nonneg : 0 ≤ (2 : ℝ) ^ j.1 := by
          positivity
        exact mul_le_mul_of_nonneg_left hlast hpowj_nonneg
      _ ≤ (2 : ℝ) ^ (n - 1) * ‖u‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right hpow_le hu_sq_nonneg
  have hrpow_sq :
      (Real.rpow 2 (((n - 1 : ℕ) : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (n - 1) := by
    let t : ℝ := (((n - 1 : ℕ) : ℝ) / 2)
    have hnat :
        (Real.rpow 2 t) ^ (2 : ℝ) = (Real.rpow 2 t) ^ (2 : ℕ) := by
      exact Real.rpow_natCast (Real.rpow 2 t) 2
    calc
      (Real.rpow 2 t) ^ 2 = (Real.rpow 2 t) ^ (2 : ℝ) := by
            exact hnat.symm
      _ = Real.rpow 2 (t * 2) := by
            exact (Real.rpow_mul (by positivity) t 2).symm
      _ = Real.rpow 2 (n - 1 : ℕ) := by
            simp [t]
      _ = (2 : ℝ) ^ (n - 1) := by
            exact Real.rpow_natCast 2 (n - 1)
  have htarget_sq :
      ‖b ⟨0, hn⟩‖ ^ 2 ≤
        (Real.rpow 2 (((n - 1 : ℕ) : ℝ) / 2) * ‖u‖) ^ 2 := by
    rw [mul_pow, hrpow_sq]
    exact hsq
  have htarget_nonneg : 0 ≤ Real.rpow 2 (((n - 1 : ℕ) : ℝ) / 2) * ‖u‖ := by
    have hrpow_nonneg : 0 ≤ Real.rpow 2 (((n - 1 : ℕ) : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    exact mul_nonneg hrpow_nonneg (norm_nonneg _)
  have hleft_nonneg : 0 ≤ ‖b ⟨0, hn⟩‖ := norm_nonneg _
  nlinarith

/-- For every pair of indices `i` and `j`, the inner product of the normalized Gram-Schmidt
vector at `i` with `B j` equals the coefficient of `B j` along the Gram-Schmidt vector
at `i` times the norm of that unnormalized vector. -/
lemma normed_inner_basis_eq_coefficient_mul_norm
    {n : ℕ}
    (B : Basis (Fin n) ℝ E)
    (i j : Fin n) :
    ⟪gramSchmidtNormed ℝ B i, B j⟫_ℝ =
      gram_schmidt_coefficient B j i * ‖gramSchmidt ℝ B i‖ := by
  have hg_ne : gramSchmidt ℝ B i ≠ 0 :=
    InnerProductSpace.gramSchmidt_ne_zero (𝕜 := ℝ) (f := B) i B.linearIndependent
  have hnorm_ne : ‖gramSchmidt ℝ B i‖ ≠ 0 := norm_ne_zero_iff.mpr hg_ne
  -- Rewrite the normalized coordinate through the Gram-Schmidt coefficient definition.
  calc
    ⟪gramSchmidtNormed ℝ B i, B j⟫_ℝ
        = (‖gramSchmidt ℝ B i‖ : ℝ)⁻¹ * ⟪gramSchmidt ℝ B i, B j⟫_ℝ := by
            simp [gramSchmidtNormed, inner_smul_left]
    _ = (‖gramSchmidt ℝ B i‖ : ℝ)⁻¹ * ⟪B j, gramSchmidt ℝ B i⟫_ℝ := by
          rw [real_inner_comm]
    _ = gram_schmidt_coefficient B j i * ‖gramSchmidt ℝ B i‖ := by
          rw [gram_schmidt_coefficient, coe_gramSchmidtBasis, div_eq_mul_inv]
          field_simp [hnorm_ne]

/-- The coordinate of `b j` in the `k`th Gram–Schmidt orthonormal direction is its
Gram–Schmidt coefficient times the corresponding unnormalized vector norm. -/
lemma orthonormalBasis_inner_eq_coefficient_mul_norm [FiniteDimensional ℝ E]
    (b : Basis (Fin n) ℝ E) (j k : Fin n) :
    let ob := gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b
    ⟪ob k, b j⟫_ℝ = gram_schmidt_coefficient b j k * ‖gramSchmidtBasis b k‖ := by
  dsimp only
  have hne : gramSchmidt ℝ b k ≠ 0 := gramSchmidt_ne_zero k b.linearIndependent
  have hnormed : gramSchmidtNormed ℝ b k ≠ 0 := by simp [gramSchmidtNormed, hne]
  rw [gramSchmidtOrthonormalBasis_apply _ hnormed]
  simpa only [coe_gramSchmidtBasis] using normed_inner_basis_eq_coefficient_mul_norm b k j

/-- In a reduced basis, the sum of the squared Gram–Schmidt norms strictly before `j`
is at most `(2^(j.val + 1) - 2)` times the squared Gram–Schmidt norm at `j`. -/
lemma IsReducedBasis.prefix_gramSchmidt_norm_sq_sum_le
    {m : ℕ}
    (b : Basis (Fin (m + 1)) ℝ E)
    (hb : IsReducedBasis b)
    (j : Fin (m + 1)) :
    ∑ i ∈ Finset.Iio j, ‖gramSchmidtBasis b i‖ ^ 2 ≤
      (((2 : ℝ) ^ (j.1 + 1)) - 2) * ‖gramSchmidtBasis b j‖ ^ 2 := by
  induction j using Fin.induction with
  | zero =>
      -- The base prefix sum is empty.
      rw [show Finset.Iio (0 : Fin (m + 1)) = ∅ by ext i; simp, Finset.sum_empty]
      norm_num
  | succ j ih =>
      have ih' :
          ∑ i ∈ Finset.Iio j.castSucc, ‖gramSchmidtBasis b i‖ ^ 2 ≤
            (((2 : ℝ) ^ (j.1 + 1)) - 2) * ‖gramSchmidtBasis b j.castSucc‖ ^ 2 := by
        simpa using ih
      have hstepHalf :
          ((1 : ℝ) / 2) * ‖gramSchmidtBasis b j.castSucc‖ ^ 2 ≤
            ‖gramSchmidtBasis b j.succ‖ ^ 2 := by
        simpa only [Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] using
          IsReducedBasis.half_gramSchmidt_norm_sq_le_next b hb j
      have hstep :
          ‖gramSchmidtBasis b j.castSucc‖ ^ 2 ≤
            2 * ‖gramSchmidtBasis b j.succ‖ ^ 2 := by
        nlinarith
      have hfactor_nonneg : 0 ≤ (2 : ℝ) ^ (j.1 + 1) - 1 := by
        have hpow_ge_one' : (1 : ℝ) ≤ (2 : ℝ) ^ (j.1 + 1) := by
          exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        linarith
      have hIioSucc : Finset.Iio j.succ = Finset.Iic j.castSucc := by
        ext i
        simp [Fin.lt_def, Fin.le_iff_val_le_val]
      -- Add the new predecessor term and use the adjacent half-growth inequality once.
      calc
        ∑ i ∈ Finset.Iio j.succ, ‖gramSchmidtBasis b i‖ ^ 2
            = ∑ i ∈ Finset.Iio j.castSucc, ‖gramSchmidtBasis b i‖ ^ 2 +
                ‖gramSchmidtBasis b j.castSucc‖ ^ 2 := by
              rw [hIioSucc, Finset.Iic_eq_cons_Iio, Finset.sum_cons]
              simp [add_comm]
        _ ≤ (((2 : ℝ) ^ (j.1 + 1)) - 2) * ‖gramSchmidtBasis b j.castSucc‖ ^ 2 +
              ‖gramSchmidtBasis b j.castSucc‖ ^ 2 := by
              nlinarith [ih']
        _ = (((2 : ℝ) ^ (j.1 + 1)) - 1) * ‖gramSchmidtBasis b j.castSucc‖ ^ 2 := by
              ring
        _ ≤ (((2 : ℝ) ^ (j.1 + 1)) - 1) * (2 * ‖gramSchmidtBasis b j.succ‖ ^ 2) := by
              exact mul_le_mul_of_nonneg_left hstep hfactor_nonneg
        _ = ((((2 : ℝ) ^ (j.succ.1 + 1)) - 2) * ‖gramSchmidtBasis b j.succ‖ ^ 2) := by
              rw [Fin.val_succ, pow_succ]
              ring

/-- The squared norm of a reduced basis vector at index `j` is at most `2^j.val` times
the squared norm of its Gram–Schmidt vector. -/
lemma IsReducedBasis.norm_sq_le_pow_two_mul_gramSchmidt_norm_sq [FiniteDimensional ℝ E]
    (b : Basis (Fin n) ℝ E) (hb : IsReducedBasis b) (j : Fin n) :
    ‖b j‖ ^ 2 ≤ (2 : ℝ) ^ j.val * ‖gramSchmidtBasis b j‖ ^ 2 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    let hdim := Module.finrank_eq_card_basis b
    let ob := gramSchmidtOrthonormalBasis hdim b
    let term : Fin (m + 1) → ℝ := fun k ↦ ⟪ob k, b j⟫_ℝ ^ 2
    have htail (k : Fin (m + 1)) (_ : k ∈ Finset.univ) (hk : k ∉ Finset.Iic j) : term k = 0 := by
      have hjk : j < k := by simpa only [Finset.mem_Iic, not_le] using hk
      have hzero : ⟪ob k, b j⟫_ℝ = 0 :=
        gramSchmidtOrthonormalBasis_inv_triangular hdim b hjk
      simp [term, hzero]
    have hdiag : ⟪ob j, b j⟫_ℝ = ‖gramSchmidtBasis b j‖ :=
      ReasLib.GramSchmidt.orthonormalBasis_inner_self_eq_norm b j
    have hoffdiag (k : Fin (m + 1)) (hk : k ∈ Finset.Iio j) :
        term k ≤ ((1 : ℝ) / 4) * ‖gramSchmidtBasis b k‖ ^ 2 := by
      have hmu := hb.condition_i (Finset.mem_Iio.mp hk)
      have hmu_sq : (gram_schmidt_coefficient b j k) ^ 2 ≤ (1 : ℝ) / 4 := by
        have hsq := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hmu
        norm_num [sq_abs] at hsq
        exact hsq
      have hcoeff : ⟪ob k, b j⟫_ℝ = gram_schmidt_coefficient b j k * ‖gramSchmidtBasis b k‖ :=
        orthonormalBasis_inner_eq_coefficient_mul_norm b j k
      dsimp only [term]
      rw [hcoeff, mul_pow]
      exact mul_le_mul_of_nonneg_right hmu_sq (sq_nonneg _)
    have hprefix : ∑ k ∈ Finset.Iio j, term k ≤
        ((1 : ℝ) / 4) * (((2 : ℝ) ^ (j.val + 1) - 2) * ‖gramSchmidtBasis b j‖ ^ 2) := by
      calc
        ∑ k ∈ Finset.Iio j, term k
            ≤ ∑ k ∈ Finset.Iio j, ((1 : ℝ) / 4) * ‖gramSchmidtBasis b k‖ ^ 2 :=
              Finset.sum_le_sum hoffdiag
        _ = ((1 : ℝ) / 4) * ∑ k ∈ Finset.Iio j, ‖gramSchmidtBasis b k‖ ^ 2 := by
              rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hb.prefix_gramSchmidt_norm_sq_sum_le b j)
              (by norm_num)
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ j.val := one_le_pow₀ (by norm_num)
    calc
      ‖b j‖ ^ 2 = ∑ k, term k := (ob.sum_sq_inner_right (b j)).symm
      _ = ∑ k ∈ Finset.Iic j, term k := (Finset.sum_subset (Finset.subset_univ _) htail).symm
      _ = ‖gramSchmidtBasis b j‖ ^ 2 + ∑ k ∈ Finset.Iio j, term k := by
            rw [Finset.Iic_eq_cons_Iio, Finset.sum_cons]
            simp only [term, hdiag]
      _ ≤ (2 : ℝ) ^ j.val * ‖gramSchmidtBasis b j‖ ^ 2 := by
            rw [pow_succ] at hprefix
            nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sq_nonneg ‖gramSchmidtBasis b j‖)]

/-- A reduced basis vector at index `j` has norm at most `2^(j/2)` times the norm of its
Gram–Schmidt vector. -/
lemma IsReducedBasis.norm_le_rpow_two_mul_gramSchmidt_norm [FiniteDimensional ℝ E]
    (b : Basis (Fin n) ℝ E) (hb : IsReducedBasis b) (j : Fin n) :
    ‖b j‖ ≤ Real.rpow 2 ((j : ℝ) / 2) * ‖gramSchmidtBasis b j‖ := by
  calc
    ‖b j‖ = Real.sqrt (‖b j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((2 : ℝ) ^ j.val * ‖gramSchmidtBasis b j‖ ^ 2) :=
      Real.sqrt_le_sqrt (hb.norm_sq_le_pow_two_mul_gramSchmidt_norm_sq b j)
    _ = Real.rpow 2 ((j : ℝ) / 2) * ‖gramSchmidtBasis b j‖ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 2
      ring

private lemma sum_fin_index_div_two (n : ℕ) :
    ∑ j : Fin n, ((j : ℝ) / 2) = (n : ℝ) * (n - 1) / 4 := by
  rw [Fin.sum_univ_eq_sum_range fun j : ℕ ↦ (j : ℝ) / 2]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- The product of the norms in a reduced basis of size `n` is bounded by
`2^(n(n - 1)/4)` times its absolute determinant in an orthonormal reference basis. -/
theorem IsReducedBasis.prod_norm_le_rpow_mul_abs_det [FiniteDimensional ℝ E]
    (b : Basis (Fin n) ℝ E) (hb : IsReducedBasis b) (e : OrthonormalBasis (Fin n) ℝ E) :
    (∏ j, ‖b j‖) ≤ Real.rpow 2 (((n : ℝ) * (n - 1)) / 4) * |e.toBasis.det b| := by
  calc
    (∏ j, ‖b j‖) ≤ ∏ j : Fin n, Real.rpow 2 ((j : ℝ) / 2) * ‖gramSchmidtBasis b j‖ :=
      Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg (b j))
        (fun j _ ↦ hb.norm_le_rpow_two_mul_gramSchmidt_norm b j)
    _ = _ := by
      have hprod : (∏ j : Fin n, Real.rpow 2 ((j : ℝ) / 2)) =
          Real.rpow 2 (∑ j : Fin n, (j : ℝ) / 2) :=
        (Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)
          (fun j : Fin n ↦ (j : ℝ) / 2) Finset.univ).symm
      rw [Finset.prod_mul_distrib, hprod, sum_fin_index_div_two,
        ← ReasLib.GramSchmidt.abs_det_eq_prod_norm e b]

/-- Pairing a vector given by an integer basis expansion with the normalized Gram-Schmidt
vector at `i` gives the norm of the unnormalized vector at `i` times the sum of the
coefficient at `i` and the Gram-Schmidt contributions from indices strictly above `i`. -/
lemma normed_inner_eq_coeff_add_tail_mul_norm
    {n : ℕ}
    (B : Basis (Fin n) ℝ E)
    (coeff : Fin n → ℤ)
    (u : E)
    (hu_eq : u = ∑ i, coeff i • B i)
    (i : Fin n) :
    ⟪gramSchmidtNormed ℝ B i, u⟫_ℝ =
      ((coeff i : ℝ) + (∑ j ∈ Finset.Ioi i,
          (coeff j : ℝ) * gram_schmidt_coefficient B j i)) *
        ‖gramSchmidt ℝ B i‖ := by
  let f : Fin n → ℝ := fun j ↦ ⟪gramSchmidtNormed ℝ B i, (coeff j : ℝ) • B j⟫_ℝ
  have hu_eq_real : u = ∑ j, (coeff j : ℝ) • B j := by
    simpa [← Int.cast_smul_eq_zsmul ℝ] using hu_eq
  have hsplit :
      ∑ j : Fin n, f j =
        ∑ j ∈ Finset.Iio i, f j + (f i + ∑ j ∈ Finset.Ioi i, f j) := by
    -- Split the full basis expansion into the indices below `i`, the diagonal term, and the tail.
    calc
      ∑ j : Fin n, f j = ∑ j ∈ Finset.Iio i, f j + ∑ j ∈ (Finset.Iio i)ᶜ, f j := by
        symm
        exact Finset.sum_add_sum_compl (Finset.Iio i) f
      _ = ∑ j ∈ Finset.Iio i, f j + ∑ j ∈ Finset.Ici i, f j := by
        have hcompl : (Finset.Iio i)ᶜ = Finset.Ici i := by
          ext j
          simp
        rw [hcompl]
      _ = ∑ j ∈ Finset.Iio i, f j + (f i + ∑ j ∈ Finset.Ioi i, f j) := by
        rw [Finset.add_sum_Ioi_eq_sum_Ici]
  have hIio_zero : ∑ j ∈ Finset.Iio i, f j = 0 := by
    -- Lower-index terms are orthogonal to the `i`-th Gram-Schmidt direction.
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j < i := Finset.mem_Iio.mp hj
    have htri : ⟪gramSchmidt ℝ B i, B j⟫_ℝ = 0 :=
      gramSchmidt_inv_triangular ℝ B hji
    rw [show f j = ⟪gramSchmidtNormed ℝ B i, (coeff j : ℝ) • B j⟫_ℝ by rfl]
    rw [inner_smul_right, gramSchmidtNormed, inner_smul_left, htri]
    ring
  have hdiag : f i = (coeff i : ℝ) * ‖gramSchmidt ℝ B i‖ := by
    -- The diagonal term contributes the current coefficient times `‖g_i‖`.
    rw [show f i = ⟪gramSchmidtNormed ℝ B i, (coeff i : ℝ) • B i⟫_ℝ by rfl]
    rw [inner_smul_right, ReasLib.GramSchmidt.normed_inner_basis_self_eq_norm B i]
  have hIoi :
      ∑ j ∈ Finset.Ioi i, f j =
        (∑ j ∈ Finset.Ioi i,
            (coeff j : ℝ) * gram_schmidt_coefficient B j i) *
          ‖gramSchmidt ℝ B i‖ := by
    -- Upper-index terms keep exactly the Gram-Schmidt coefficients of the later basis vectors.
    calc
      ∑ j ∈ Finset.Ioi i, f j
          = ∑ j ∈ Finset.Ioi i,
              ((coeff j : ℝ) * gram_schmidt_coefficient B j i) *
                ‖gramSchmidt ℝ B i‖ := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [show f j = ⟪gramSchmidtNormed ℝ B i, (coeff j : ℝ) • B j⟫_ℝ by rfl]
              rw [inner_smul_right, normed_inner_basis_eq_coefficient_mul_norm B i j]
              ring
      _ = (∑ j ∈ Finset.Ioi i,
              (coeff j : ℝ) * gram_schmidt_coefficient B j i) *
            ‖gramSchmidt ℝ B i‖ := by
              rw [Finset.sum_mul]
  -- Assemble the three pieces of the coordinate expansion.
  calc
    ⟪gramSchmidtNormed ℝ B i, u⟫_ℝ = ∑ j : Fin n, f j := by
      rw [hu_eq_real, inner_sum]
    _ = ∑ j ∈ Finset.Iio i, f j + (f i + ∑ j ∈ Finset.Ioi i, f j) := hsplit
    _ = ((coeff i : ℝ) + ∑ j ∈ Finset.Ioi i,
          (coeff j : ℝ) * gram_schmidt_coefficient B j i) *
        ‖gramSchmidt ℝ B i‖ := by
          rw [hIio_zero, hdiag, hIoi]
          ring

/-- For a shortest nonzero vector in the integer span of a reduced basis, the absolute value
of the triangular Gram-Schmidt coordinate at `i` is at most `2^i.val`. -/
lemma IsReducedBasis.abs_gramSchmidt_coord_le_two_pow
    {n : ℕ}
    (hn : 0 < n)
    (B : Basis (Fin n) ℝ E)
    (hBred : IsReducedBasis B)
    (u : E)
    (hu_shortest : B.integerSpan.IsShortestNonzeroVector u)
    (coeff : Fin n → ℤ)
    (hu_eq : u = ∑ i, coeff i • B i)
    (i : Fin n) :
    |(coeff i : ℝ) + (∑ j ∈ Finset.Ioi i,
        (coeff j : ℝ) * gram_schmidt_coefficient B j i)|
      ≤ (2 : ℝ) ^ i.1 := by
  let α : ℝ :=
    (coeff i : ℝ) + ∑ j ∈ Finset.Ioi i,
      (coeff j : ℝ) * gram_schmidt_coefficient B j i
  let b0 : Fin n := ⟨0, hn⟩
  have hmem_b0 : B b0 ∈ B.integerSpan := by
    refine Submodule.subset_span ?_
    exact ⟨b0, rfl⟩
  have hshort : ‖u‖ ≤ ‖B b0‖ :=
    hu_shortest.norm_le hmem_b0 (B.ne_zero b0)
  have hcoord :
      ⟪gramSchmidtNormed ℝ B i, u⟫_ℝ = α * ‖gramSchmidt ℝ B i‖ := by
    simpa [α] using normed_inner_eq_coeff_add_tail_mul_norm B coeff u hu_eq i
  have hcoord_norm : |α| * ‖gramSchmidt ℝ B i‖ ≤ ‖u‖ := by
    -- The normalized Gram-Schmidt direction has unit norm, so the coordinate is controlled by
    -- the norm of `u`.
    calc
      |α| * ‖gramSchmidt ℝ B i‖ = ‖⟪gramSchmidtNormed ℝ B i, u⟫_ℝ‖ := by
        rw [hcoord, norm_mul, Real.norm_eq_abs, norm_norm]
      _ ≤ ‖gramSchmidtNormed ℝ B i‖ * ‖u‖ := norm_inner_le_norm _ _
      _ = ‖u‖ := by
        simp [gramSchmidtNormed_unit_length i B.linearIndependent]
  have hcoord_sq : |α| ^ 2 * ‖gramSchmidt ℝ B i‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hsquare : (|α| * ‖gramSchmidt ℝ B i‖) ^ 2 ≤ ‖u‖ ^ 2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg _)).2 hcoord_norm
    nlinarith [hsquare]
  have hshort_sq : ‖u‖ ^ 2 ≤ ‖B b0‖ ^ 2 := by
    have hsquare := mul_self_le_mul_self (norm_nonneg u) hshort
    simpa [pow_two] using hsquare
  have hfirst :
      ‖B b0‖ ^ 2 ≤ (2 : ℝ) ^ i.1 * ‖gramSchmidt ℝ B i‖ ^ 2 :=
    IsReducedBasis.first_norm_sq_le_pow_two_mul_gramSchmidt hn B hBred i
  have hg_ne : gramSchmidt ℝ B i ≠ 0 :=
    InnerProductSpace.gramSchmidt_ne_zero (𝕜 := ℝ) (f := B) i B.linearIndependent
  have hnorm_sq_pos : 0 < ‖gramSchmidt ℝ B i‖ ^ 2 := by
    positivity
  have hsq : |α| ^ 2 ≤ (2 : ℝ) ^ i.1 := by
    nlinarith [hcoord_sq, hshort_sq, hfirst, hnorm_sq_pos]
  have hpow_one : (1 : ℝ) ≤ (2 : ℝ) ^ i.1 := by
    exact one_le_pow₀ (by norm_num)
  -- `|α|^2 ≤ 2^i` is stronger than needed; use `2^i ≥ 1` to return to a linear bound.
  nlinarith [hsq, abs_nonneg α, hpow_one]

/-- For a shortest nonzero vector in the integer span of a reduced basis, the absolute value of
its integer coefficient at `i` is at most `2^i.val` plus half the sum of the absolute values
of its coefficients at indices strictly above `i`. -/
lemma IsReducedBasis.abs_coeff_le_two_pow_add_half_tail
    {n : ℕ}
    (hn : 0 < n)
    (B : Basis (Fin n) ℝ E)
    (hBred : IsReducedBasis B)
    (u : E)
    (hu_shortest : B.integerSpan.IsShortestNonzeroVector u)
    (coeff : Fin n → ℤ)
    (hu_eq : u = ∑ i, coeff i • B i)
    (i : Fin n) :
    (|coeff i| : ℝ) ≤
      (2 : ℝ) ^ i.1 + (1 / 2 : ℝ) * (∑ j ∈ Finset.Ioi i, (|coeff j| : ℝ)) := by
  let tail : ℝ :=
    ∑ j ∈ Finset.Ioi i, (coeff j : ℝ) * gram_schmidt_coefficient B j i
  have halpha :
      |(coeff i : ℝ) + tail| ≤ (2 : ℝ) ^ i.1 := by
    simpa [tail] using
      IsReducedBasis.abs_gramSchmidt_coord_le_two_pow hn B hBred u hu_shortest coeff hu_eq i
  have htail :
      |tail| ≤ (1 / 2 : ℝ) * ∑ j ∈ Finset.Ioi i, (|coeff j| : ℝ) := by
    -- Bound the tail by the size-reduction inequalities `|μ_{j,i}| ≤ 1 / 2`.
    calc
      |tail|
          = |∑ j ∈ Finset.Ioi i,
              (coeff j : ℝ) * gram_schmidt_coefficient B j i| := by
                simp [tail]
      _ ≤ ∑ j ∈ Finset.Ioi i,
            |(coeff j : ℝ) * gram_schmidt_coefficient B j i| := by
              exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.Ioi i,
            |(coeff j : ℝ)| * |gram_schmidt_coefficient B j i| := by
              simp [abs_mul]
      _ ≤ ∑ j ∈ Finset.Ioi i,
            |(coeff j : ℝ)| * (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum ?_
              intro j hj
              exact mul_le_mul_of_nonneg_left
                (hBred.condition_i (Finset.mem_Ioi.mp hj))
                (abs_nonneg _)
      _ = ∑ j ∈ Finset.Ioi i, (|coeff j| : ℝ) * (1 / 2 : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rfl
      _ = (∑ j ∈ Finset.Ioi i, (|coeff j| : ℝ)) * (1 / 2 : ℝ) := by
            rw [Finset.sum_mul]
      _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.Ioi i, (|coeff j| : ℝ) := by
            ring
  have hsplit :
      (|coeff i| : ℝ) ≤ |(coeff i : ℝ) + tail| + |tail| := by
    -- Rewrite `coeff i` as the difference between the whole coordinate and the tail.
    have hcoeff_eq : ((coeff i : ℝ) + tail) - tail = (coeff i : ℝ) := by
      ring
    calc
      (|coeff i| : ℝ) = |(coeff i : ℝ)| := by
        rfl
      _ = |((coeff i : ℝ) + tail) - tail| := by
        rw [hcoeff_eq]
      _ ≤ |(coeff i : ℝ) + tail| + |tail| := by
        simpa using abs_sub ((coeff i : ℝ) + tail) tail
  exact le_trans hsplit (add_le_add halpha htail)

/-- For a shortest nonzero vector in the integer span of a reduced basis of size `m + 1`,
the sum of the absolute values of its integer coefficients at indices `j ≥ i` is at most
`2^i.val * (3^((m + 1) - i.val) - 1)`. -/
lemma IsReducedBasis.sum_abs_coeff_tail_le
    {m : ℕ}
    (B : Basis (Fin (m + 1)) ℝ E)
    (hBred : IsReducedBasis B)
    (u : E)
    (hu_shortest : B.integerSpan.IsShortestNonzeroVector u)
    (coeff : Fin (m + 1) → ℤ)
    (hu_eq : u = ∑ i, coeff i • B i) :
    ∀ i : Fin (m + 1),
      (∑ j ∈ Finset.Ici i, (|coeff j| : ℝ))
        ≤ (2 : ℝ) ^ i.1 * ((3 : ℝ) ^ ((m + 1) - i.1) - 1) := by
  intro i
  refine Fin.reverseInduction ?_ ?_ i
  · have hlast :
        (|coeff (Fin.last m)| : ℝ) ≤ (2 : ℝ) ^ (Fin.last m).1 := by
      -- At the last index there is no remaining tail term.
      have hrecur :=
        IsReducedBasis.abs_coeff_le_two_pow_add_half_tail (Nat.succ_pos m) B hBred u hu_shortest coeff hu_eq
          (Fin.last m)
      have htail_zero : ∑ j ∈ Finset.Ioi (Fin.last m), (|coeff j| : ℝ) = 0 := by
        have hset : Finset.Ioi (Fin.last m) = ∅ := by
          ext j
          simp [Fin.lt_def, Fin.last]
          omega
        rw [hset]
        simp
      rw [htail_zero] at hrecur
      simpa using hrecur
    calc
      ∑ j ∈ Finset.Ici (Fin.last m), (|coeff j| : ℝ) = (|coeff (Fin.last m)| : ℝ) := by
        have hset : Finset.Ici (Fin.last m) = {Fin.last m} := by
          ext j
          simp only [Finset.mem_Ici, Finset.mem_singleton]
          constructor
          · intro hj
            apply Fin.ext
            have hj' : m ≤ j.1 := by
              exact Fin.le_iff_val_le_val.mp hj
            have hj'' : j.1 ≤ m := Nat.le_of_lt_succ j.2
            simp [Fin.last]
            omega
          · intro hj
            subst hj
            simp
        rw [hset]
        simp
      _ ≤ (2 : ℝ) ^ (Fin.last m).1 := hlast
      _ ≤ (2 : ℝ) ^ (Fin.last m).1 * ((3 : ℝ) ^ ((m + 1) - (Fin.last m).1) - 1) := by
        simp [Fin.last]
        nlinarith [show 0 ≤ (2 : ℝ) ^ m by positivity]
  · intro j ih
    have hrecur :
        (|coeff j.castSucc| : ℝ) ≤
          (2 : ℝ) ^ j.1 + (1 / 2 : ℝ) * ∑ k ∈ Finset.Ioi j.castSucc, (|coeff k| : ℝ) := by
      simpa using
        IsReducedBasis.abs_coeff_le_two_pow_add_half_tail (Nat.succ_pos m) B hBred u hu_shortest coeff hu_eq
          j.castSucc
    have htail_eq :
        ∑ k ∈ Finset.Ioi j.castSucc, (|coeff k| : ℝ) =
          ∑ k ∈ Finset.Ici j.succ, (|coeff k| : ℝ) := by
      -- Moving one step to the right replaces the strict tail by the inclusive tail.
      have hset : Finset.Ioi j.castSucc = Finset.Ici j.succ := by
        ext k
        simp only [Finset.mem_Ioi, Finset.mem_Ici]
        change j.1 < k.1 ↔ j.1 + 1 ≤ k.1
        omega
      rw [hset]
    have ih' :
        ∑ k ∈ Finset.Ici j.succ, (|coeff k| : ℝ) ≤
          (2 : ℝ) ^ (j.1 + 1) * ((3 : ℝ) ^ (m - j.1) - 1) := by
      simpa using ih
    have hpow2 : (2 : ℝ) ^ (j.1 + 1) = 2 * (2 : ℝ) ^ j.1 := by
      rw [pow_succ]
      ring
    have hpow3 : (3 : ℝ) ^ ((m + 1) - j.1) = 3 * (3 : ℝ) ^ (m - j.1) := by
      have hj : j.1 < m := j.2
      have hNat : (m + 1) - j.1 = (m - j.1) + 1 := by
        omega
      rw [hNat, pow_succ]
      ring
    -- The current tail is the current coefficient plus the next tail.
    calc
      ∑ k ∈ Finset.Ici j.castSucc, (|coeff k| : ℝ)
          = (|coeff j.castSucc| : ℝ) + ∑ k ∈ Finset.Ioi j.castSucc, (|coeff k| : ℝ) := by
              symm
              exact Finset.add_sum_Ioi_eq_sum_Ici (a := j.castSucc)
                (f := fun k ↦ (|coeff k| : ℝ))
      _ ≤ (2 : ℝ) ^ j.1 + (3 / 2 : ℝ) * ∑ k ∈ Finset.Ioi j.castSucc, (|coeff k| : ℝ) := by
            nlinarith [hrecur]
      _ = (2 : ℝ) ^ j.1 + (3 / 2 : ℝ) * ∑ k ∈ Finset.Ici j.succ, (|coeff k| : ℝ) := by
            rw [htail_eq]
      _ ≤ (2 : ℝ) ^ j.1 +
            (3 / 2 : ℝ) * ((2 : ℝ) ^ (j.1 + 1) * ((3 : ℝ) ^ (m - j.1) - 1)) := by
              gcongr
      _ ≤ (2 : ℝ) ^ j.1 * ((3 : ℝ) ^ ((m + 1) - j.1) - 1) := by
            rw [hpow2, hpow3]
            have hpow_nonneg : 0 ≤ (2 : ℝ) ^ j.1 := by
              positivity
            nlinarith

/-- If `B` is a reduced basis of size `n`, `u` is a shortest nonzero vector in its integer span,
and `u = ∑ i, coeff i • B i`, then every coefficient satisfies `|coeff i| ≤ 3^n`. -/
theorem IsReducedBasis.abs_coeff_le_three_pow_of_shortest
    {n : ℕ}
    (B : Basis (Fin n) ℝ E)
    (hBred : IsReducedBasis B)
    (u : E)
    (hu_shortest : B.integerSpan.IsShortestNonzeroVector u)
    (coeff : Fin n → ℤ)
    (hu_eq : u = ∑ i, coeff i • B i) :
    ∀ i : Fin n, |coeff i| ≤ (3 : ℤ) ^ n := by
  cases n with
  | zero =>
      intro i
      exact Fin.elim0 i
  | succ m =>
      intro i
      -- Bound the current term by the inclusive coefficient tail.
      have htail :
          (∑ j ∈ Finset.Ici i, (|coeff j| : ℝ))
            ≤ (2 : ℝ) ^ i.1 * ((3 : ℝ) ^ ((m + 1) - i.1) - 1) :=
        IsReducedBasis.sum_abs_coeff_tail_le B hBred u hu_shortest coeff hu_eq i
      have hterm :
          (|coeff i| : ℝ) ≤ ∑ j ∈ Finset.Ici i, (|coeff j| : ℝ) := by
        -- The current coefficient is one nonnegative term inside the tail sum.
        simpa using
          (Finset.single_le_sum
            (f := fun j ↦ (|coeff j| : ℝ))
            (fun j _ ↦ by positivity)
            (by simp : i ∈ Finset.Ici i))
      have hpow3_nonneg : 0 ≤ (3 : ℝ) ^ ((m + 1) - i.1) := by
        positivity
      have hmain_real :
          (|coeff i| : ℝ) ≤ (2 : ℝ) ^ i.1 * (3 : ℝ) ^ ((m + 1) - i.1) := by
        calc
          (|coeff i| : ℝ) ≤ ∑ j ∈ Finset.Ici i, (|coeff j| : ℝ) := hterm
          _ ≤ (2 : ℝ) ^ i.1 * ((3 : ℝ) ^ ((m + 1) - i.1) - 1) := htail
          _ ≤ (2 : ℝ) ^ i.1 * (3 : ℝ) ^ ((m + 1) - i.1) := by
                gcongr
                nlinarith
      have hpow2_le :
          (2 : ℝ) ^ i.1 ≤ (3 : ℝ) ^ i.1 := by
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) i.1
      have hreal :
          (|coeff i| : ℝ) ≤ (3 : ℝ) ^ (m + 1) := by
        calc
          (|coeff i| : ℝ) ≤ (2 : ℝ) ^ i.1 * (3 : ℝ) ^ ((m + 1) - i.1) := hmain_real
          _ ≤ (3 : ℝ) ^ i.1 * (3 : ℝ) ^ ((m + 1) - i.1) := by
                have hpow3_nonneg' : 0 ≤ (3 : ℝ) ^ ((m + 1) - i.1) := by
                  positivity
                exact mul_le_mul_of_nonneg_right hpow2_le hpow3_nonneg'
          _ = (3 : ℝ) ^ (m + 1) := by
                rw [← pow_add]
                have hi_le : i.1 ≤ m + 1 := Nat.le_of_lt i.2
                rw [Nat.add_sub_of_le hi_le]
      have hreal_int :
          (|coeff i| : ℝ) ≤ (((3 : ℤ) ^ (m + 1) : ℤ) : ℝ) := by
        simpa using hreal
      exact_mod_cast hreal_int

end

end ReasLib.Optimization.IntegerProgramming.BasisReduction

open ReasLib.Optimization.IntegerProgramming.BasisReduction

/-- For a nonsingular square real matrix with reduced Euclidean column basis, the product
of its column norms is at most `2^(n(n - 1)/4)` times its absolute determinant. -/
theorem Matrix.reduced_columnNormProduct_le_abs_det
    {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (hreduced : IsReducedBasis (euclideanBasisOfMatrix B hB)) :
    B.columnNormProduct ≤ Real.rpow 2 (((n : ℝ) * (n - 1)) / 4) * |B.det| := by
  simpa only [Matrix.columnNormProduct_eq, euclideanBasisOfMatrix_apply_eq_col,
    basisFun_det_euclideanBasisOfMatrix_eq_det] using
    hreduced.prod_norm_le_rpow_mul_abs_det (euclideanBasisOfMatrix B hB)
      (EuclideanSpace.basisFun (Fin n) ℝ)
