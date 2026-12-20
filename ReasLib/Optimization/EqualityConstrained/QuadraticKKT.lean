/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import ReasLib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# KKT systems for equality-constrained quadratic programs

The block equations for the primal point and multiplier are represented by
the signed matrix `[[G, -A], [-Aᵀ, 0]]`. With full constraint rank, its
invertibility is equivalent to invertibility of the Hessian reduced to the
constraint kernel. Positive definiteness of the reduced Hessian therefore
gives a unique solution for each right-hand side. The module also gives
Schur-complement and null-space formulas for the inverse blocks.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 9.3.
-/

public section

open Matrix

noncomputable section

section

variable {R : Type*} [Ring R]
variable {n m : ℕ}

/-- The block KKT matrix `[[G, -A], [-Aᵀ, 0]]` for an equality-constrained quadratic program. -/
@[expose] def kktMatrix (G : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin n) (Fin m) R) :
    Matrix (Sum (Fin n) (Fin m)) (Sum (Fin n) (Fin m)) R :=
  Matrix.fromBlocks G (-A) (-A.transpose) 0

/-- Unfolding `kktMatrix G A` gives the block matrix `[[G, -A], [-Aᵀ, 0]]`. -/
theorem kktMatrix_eq (G : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin n) (Fin m) R) :
    kktMatrix G A = Matrix.fromBlocks G (-A) (-A.transpose) 0 := rfl

/-- A pair `(x, λ)` satisfies the block KKT system with right-hand side `(rhs₁, rhs₂)` when
`G.mulVec x - A.mulVec λ = rhs₁` and `-A.transpose.mulVec x = rhs₂`. -/
structure SatisfiesEqualityConstrainedQpKKTSystem
    (G : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin n) (Fin m) R)
    (rhs₁ : Fin n → R) (rhs₂ : Fin m → R) (x : Fin n → R) (lam : Fin m → R) : Prop where
  primal_eq : G.mulVec x - A.mulVec lam = rhs₁
  dual_eq : -A.transpose.mulVec x = rhs₂

/-- Unfolding `SatisfiesEqualityConstrainedQpKKTSystem G A rhs₁ rhs₂ x lam` gives the
primal and dual block equations. -/
theorem satisfiesEqualityConstrainedQpKKTSystem_iff
    (G : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin n) (Fin m) R)
    (rhs₁ : Fin n → R) (rhs₂ : Fin m → R) (x : Fin n → R) (lam : Fin m → R) :
    SatisfiesEqualityConstrainedQpKKTSystem G A rhs₁ rhs₂ x lam ↔
      G.mulVec x - A.mulVec lam = rhs₁ ∧ -A.transpose.mulVec x = rhs₂ := by
  refine ⟨fun h ↦ ⟨h.primal_eq, h.dual_eq⟩, ?_⟩
  rintro ⟨hPrimal, hDual⟩
  exact ⟨hPrimal, hDual⟩

end

section

variable {R : Type*} [Semiring R]
variable {n m k : ℕ}

/-- A matrix `Z` is a reduced-null-space matrix for `A` when its range is exactly `ker Aᵀ`. -/
structure IsReducedNullMatrix
    (A : Matrix (Fin n) (Fin m) R) (Z : Matrix (Fin n) (Fin k) R) : Prop where
  mem_ker : ∀ u : Fin k → R, A.transpose.mulVec (Z.mulVec u) = 0
  eq_mulVec :
    ∀ p : Fin n → R, A.transpose.mulVec p = 0 → ∃ u : Fin k → R, Z.mulVec u = p

/-- If `Aᵀ Z = 0` and every vector in the kernel of `Aᵀ` is in the range of `Z`, then
`Z` is a reduced-null-space matrix for `A`. -/
def IsReducedNullMatrix.ofTransposeMulEqZero
    (A : Matrix (Fin n) (Fin m) R) (Z : Matrix (Fin n) (Fin k) R)
    (hZero : A.transpose * Z = 0)
    (hCover : ∀ p : Fin n → R, A.transpose.mulVec p = 0 → ∃ u : Fin k → R, Z.mulVec u = p) :
    IsReducedNullMatrix A Z where
  mem_ker u := by
    rw [Matrix.mulVec_mulVec u A.transpose Z, hZero, Matrix.zero_mulVec]
  eq_mulVec := hCover

/-- Unfolding `IsReducedNullMatrix A Z` gives the kernel-inclusion and kernel-surjectivity
conditions for the reduced-null-space matrix `Z`. -/
theorem isReducedNullMatrix_iff
    (A : Matrix (Fin n) (Fin m) R) (Z : Matrix (Fin n) (Fin k) R) :
    IsReducedNullMatrix A Z ↔
      (∀ u : Fin k → R, A.transpose.mulVec (Z.mulVec u) = 0) ∧
        ∀ p : Fin n → R, A.transpose.mulVec p = 0 → ∃ u : Fin k → R, Z.mulVec u = p := by
  refine ⟨fun h ↦ ⟨h.mem_ker, h.eq_mulVec⟩, ?_⟩
  rintro ⟨hKer, hSurj⟩
  exact ⟨hKer, hSurj⟩

end

variable {n m k : ℕ}

/-- Multiplying the block vector `(x, λ)` by the KKT matrix
is equivalent to satisfying the two KKT equations with right-hand side `(rhs₁, rhs₂)`. -/
private lemma kktMatrix_mulVec_sumElim_iff_ring {R : Type*} [Ring R]
    (G : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin n) (Fin m) R)
    (rhs₁ : Fin n → R) (rhs₂ : Fin m → R) (x : Fin n → R) (lam : Fin m → R) :
    (kktMatrix G A).mulVec (Sum.elim x lam) = Sum.elim rhs₁ rhs₂ ↔
      SatisfiesEqualityConstrainedQpKKTSystem G A rhs₁ rhs₂ x lam := by
  rw [kktMatrix_eq, Matrix.fromBlocks_mulVec, satisfiesEqualityConstrainedQpKKTSystem_iff]
  simp only [Matrix.neg_mulVec, Matrix.zero_mulVec, add_zero, ← sub_eq_add_neg]
  change Sum.elim (G.mulVec x - A.mulVec lam) (-A.transpose.mulVec x) =
    Sum.elim rhs₁ rhs₂ ↔ _
  -- Split the block-vector identity into its primal and dual components.
  constructor
  · intro hVec
    exact ⟨funext fun i ↦ congrFun hVec (Sum.inl i),
      funext fun i ↦ congrFun hVec (Sum.inr i)⟩
  · rintro ⟨hPrimal, hDual⟩
    rw [hPrimal, hDual]

/-- If the signed KKT matrix maps the block vector `(x, lam)` to `(rhs₁, rhs₂)`, then
`(x, lam)` satisfies the two KKT equations with those right-hand sides. -/
def SatisfiesEqualityConstrainedQpKKTSystem.ofMulVecEq {R : Type*} [Ring R]
    (G : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin n) (Fin m) R)
    (rhs₁ : Fin n → R) (rhs₂ : Fin m → R) (x : Fin n → R) (lam : Fin m → R)
    (h : (kktMatrix G A).mulVec (Sum.elim x lam) = Sum.elim rhs₁ rhs₂) :
    SatisfiesEqualityConstrainedQpKKTSystem G A rhs₁ rhs₂ x lam :=
  (kktMatrix_mulVec_sumElim_iff_ring G A rhs₁ rhs₂ x lam).1 h

/-- Multiplying the block vector `(x, λ)` by the KKT matrix
is equivalent to satisfying the two KKT equations with right-hand side `(rhs₁, rhs₂)`. -/
lemma kktMatrix_mulVec_sumElim_iff
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (rhs₁ : Fin n → ℝ) (rhs₂ : Fin m → ℝ) (x : Fin n → ℝ) (lam : Fin m → ℝ) :
    (kktMatrix G A).mulVec (Sum.elim x lam) = Sum.elim rhs₁ rhs₂ ↔
      SatisfiesEqualityConstrainedQpKKTSystem G A rhs₁ rhs₂ x lam :=
  kktMatrix_mulVec_sumElim_iff_ring G A rhs₁ rhs₂ x lam

/-- If the range of `Z` equals the kernel of `Aᵀ`, then `Aᵀ Z = 0`. -/
lemma transpose_mul_reducedBasis_eq_zero {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin m) R) (Z : Matrix (Fin n) (Fin k) R) (hZ : IsReducedNullMatrix A Z) :
    A.transpose * Z = 0 := by
  -- Test the product on each basis vector to turn the kernel condition into a matrix equality.
  apply Matrix.ext
  intro i j
  have hColumn : (A.transpose * Z).col j = 0 := by
    calc
      (A.transpose * Z).col j = (A.transpose * Z).mulVec (Pi.single j 1) := by
        symm
        exact Matrix.mulVec_single_one (A.transpose * Z) j
      _ = A.transpose.mulVec (Z.mulVec (Pi.single j 1)) := by
        symm
        exact Matrix.mulVec_mulVec (Pi.single j 1) A.transpose Z
      _ = 0 := hZ.mem_ker (Pi.single j 1)
  exact congrFun hColumn i

section

variable {𝕜 : Type*} [Field 𝕜]

/-- A reduced-null-space matrix `Z` for `Aᵀ` has linear-map range equal to the kernel of `A`. -/
lemma IsReducedNullMatrix.range_eq_ker_of_transpose
    (A : Matrix (Fin m) (Fin n) 𝕜)
    (Z : Matrix (Fin n) (Fin k) 𝕜)
    (hZ : IsReducedNullMatrix Aᵀ Z) :
    LinearMap.range (Matrix.toLin' Z) = LinearMap.ker (Matrix.toLin' A) := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    simpa only [Matrix.toLin'_apply, Matrix.transpose_transpose] using hZ.mem_ker u
  · intro hp
    rw [LinearMap.mem_ker] at hp
    obtain ⟨u, hu⟩ := hZ.eq_mulVec p (by
      simpa only [Matrix.transpose_transpose, Matrix.toLin'_apply] using hp)
    exact ⟨u, hu⟩

/-- If `A` has full row rank and the `n - m` columns of `Z` span its kernel, then each
vector in that kernel has unique reduced coordinates under `Z.mulVec`. -/
lemma IsReducedNullMatrix.injective_mulVec_of_rank_eq
    (A : Matrix (Fin m) (Fin n) 𝕜)
    (Z : Matrix (Fin n) (Fin (n - m)) 𝕜)
    (hA : Matrix.rank A = m)
    (hZ : IsReducedNullMatrix Aᵀ Z) :
    Function.Injective Z.mulVec := by
  have hRangeEq : LinearMap.range (Matrix.toLin' Z) = LinearMap.ker (Matrix.toLin' A) :=
    IsReducedNullMatrix.range_eq_ker_of_transpose A Z hZ
  have hKerA : Module.finrank 𝕜 (LinearMap.ker (Matrix.toLin' A)) = n - m := by
    rw [Matrix.toLin'_apply', finrank_matrix_kernel_eq_ambient_sub_rank, hA]
  have hRangeZ : Module.finrank 𝕜 (LinearMap.range (Matrix.toLin' Z)) = n - m := by
    rw [hRangeEq]
    exact hKerA
  have hRankZ : Matrix.rank Z = n - m := by
    rw [Matrix.range_toLin'] at hRangeZ
    rw [Matrix.rank_eq_finrank_span_cols]
    exact hRangeZ
  -- Once the range count matches the number of reduced coordinates, the rectangular injectivity
  -- lemma closes the null-space coordinate map.
  exact (Matrix.mulVec_injective_iff_rank_eq_card Z).mpr
    (by simpa only [Fintype.card_fin] using hRankZ)

/-- If `A` has full row rank and the `n - m` columns of `Z` span its kernel, then
the range of `Aᵀ` is the kernel of `Zᵀ`, the orthogonal complement with respect to the
coordinate dot product. -/
lemma IsReducedNullMatrix.range_transpose_eq_ker_transpose_of_rank_eq
    (A : Matrix (Fin m) (Fin n) 𝕜)
    (Z : Matrix (Fin n) (Fin (n - m)) 𝕜)
    (hA : Matrix.rank A = m)
    (hZ : IsReducedNullMatrix Aᵀ Z) :
    LinearMap.range (Matrix.toLin' Aᵀ) = LinearMap.ker (Matrix.toLin' Zᵀ) := by
  have hAZ : A * Z = 0 := by
    simpa only [Matrix.transpose_transpose] using transpose_mul_reducedBasis_eq_zero Aᵀ Z hZ
  have hZTA : Zᵀ * Aᵀ = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hAZ
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro p ⟨lam, rfl⟩
    rw [LinearMap.mem_ker]
    calc
      Matrix.toLin' Zᵀ (Matrix.toLin' Aᵀ lam) = Zᵀ.mulVec (Aᵀ.mulVec lam) := by
        simp [Matrix.toLin'_apply]
      _ = (Zᵀ * Aᵀ).mulVec lam := by
        exact Matrix.mulVec_mulVec lam Zᵀ Aᵀ
      _ = 0 := by simp [hZTA]
  · have hRangeAT : Module.finrank 𝕜 (LinearMap.range (Matrix.toLin' Aᵀ)) = m := by
      rw [Matrix.range_toLin', ← Matrix.rank_eq_finrank_span_cols]
      simpa [Matrix.rank_transpose] using hA
    have hZInj : Function.Injective Z.mulVec :=
      IsReducedNullMatrix.injective_mulVec_of_rank_eq A Z hA hZ
    have hToLinZInj : Function.Injective (Matrix.toLin' Z) := by
      intro u₁ u₂ hEq
      exact hZInj (by simpa [Matrix.toLin'_apply] using hEq)
    have hRangeZT : Module.finrank 𝕜 (LinearMap.range (Matrix.toLin' Zᵀ)) = n - m := by
      have hRangeZ : Module.finrank 𝕜 (LinearMap.range (Matrix.toLin' Z)) = n - m := by
        simpa using LinearMap.finrank_range_of_inj hToLinZInj
      have hRankZ : Matrix.rank Z = n - m := by
        rw [Matrix.range_toLin'] at hRangeZ
        rw [Matrix.rank_eq_finrank_span_cols]
        exact hRangeZ
      rw [Matrix.range_toLin', ← Matrix.rank_eq_finrank_span_cols]
      simpa [Matrix.rank_transpose] using hRankZ
    have hdim : Module.finrank 𝕜 (Fin n → 𝕜) = n := by
      simp
    have hKerZT_sum :
        Module.finrank 𝕜 (LinearMap.ker (Matrix.toLin' Zᵀ)) + (n - m) = n := by
      simpa [add_comm, hRangeZT, hdim] using
        LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' Zᵀ)
    have hKerZT : Module.finrank 𝕜 (LinearMap.ker (Matrix.toLin' Zᵀ)) = m := by
      have hmn : m ≤ n := by
        rw [← hA]
        exact Matrix.rank_le_width A
      have hKerZT' :
          Module.finrank 𝕜 (LinearMap.ker (Matrix.toLin' Zᵀ)) = n - (n - m) :=
        Nat.eq_sub_of_add_eq hKerZT_sum
      simpa [Nat.sub_sub_self hmn] using hKerZT'
    exact hRangeAT.trans hKerZT.symm

/-- Over a field, suppose the `m × n` matrix `A` has full row rank and the `n - m` columns
of `Z` span its kernel. The KKT matrix `[[B, Aᵀ], [A, 0]] = kktMatrix B (-Aᵀ)` is
nonsingular exactly when the reduced Hessian `Zᵀ B Z` is nonsingular for any square `B`. -/
theorem kktMatrix_isUnit_iff_isUnit_reducedHessian
    (B : Matrix (Fin n) (Fin n) 𝕜)
    (A : Matrix (Fin m) (Fin n) 𝕜)
    (Z : Matrix (Fin n) (Fin (n - m)) 𝕜)
    (hA : Matrix.rank A = m)
    (hZ : IsReducedNullMatrix Aᵀ Z) :
    IsUnit (kktMatrix B (-Aᵀ)) ↔
      IsUnit (Zᵀ * B * Z) := by
  constructor
  · intro hKKT
    apply (Matrix.mulVec_injective_iff_isUnit).mp
    intro u₁ u₂ hu
    let u : Fin (n - m) → 𝕜 := u₁ - u₂
    have huZero : (Zᵀ * B * Z).mulVec u = 0 := by
      simp [u, Matrix.mulVec_sub, hu]
    let p : Fin n → 𝕜 := Z.mulVec u
    have hpCompressed : Zᵀ.mulVec (B.mulVec p) = 0 := by
      -- Compress the reduced-Hessian kernel equation back to the primal-space vector `p = Z u`.
      calc
        Zᵀ.mulVec (B.mulVec p) = (Zᵀ * B * Z).mulVec u := by
          dsimp [p]
          rw [Matrix.mul_assoc]
          symm
          simp [Matrix.mulVec_mulVec]
        _ = 0 := huZero
    have hpMemKer : B.mulVec p ∈ LinearMap.ker (Matrix.toLin' Zᵀ) := by
      rw [LinearMap.mem_ker]
      simpa [Matrix.toLin'_apply] using hpCompressed
    have hRangeEq : LinearMap.range (Matrix.toLin' Aᵀ) = LinearMap.ker (Matrix.toLin' Zᵀ) :=
      IsReducedNullMatrix.range_transpose_eq_ker_transpose_of_rank_eq A Z hA hZ
    have hNegMemRange : -B.mulVec p ∈ LinearMap.range (Matrix.toLin' Aᵀ) := by
      simpa [hRangeEq] using Submodule.neg_mem (LinearMap.ker (Matrix.toLin' Zᵀ)) hpMemKer
    obtain ⟨lam, hlam⟩ := hNegMemRange
    have hLam : Aᵀ.mulVec lam = -B.mulVec p := by
      simpa [Matrix.toLin'_apply] using hlam
    have hPrimal : B.mulVec p + Aᵀ.mulVec lam = 0 := by
      -- The range/ker complement produces the Lagrange multiplier that closes the primal block.
      rw [hLam]
      simp
    have hDual : A.mulVec p = 0 := by
      -- The reduced-null-space condition keeps `p` inside `ker A`.
      dsimp [p]
      simpa only [Matrix.transpose_transpose] using hZ.mem_ker u
    have hSystem : SatisfiesEqualityConstrainedQpKKTSystem B (-Aᵀ) 0 0 p lam := by
      constructor
      · simpa only [Matrix.neg_mulVec, sub_neg_eq_add] using hPrimal
      · simpa only [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mulVec,
          neg_neg] using hDual
    have hKernel : (kktMatrix B (-Aᵀ)).mulVec (Sum.elim p lam) = 0 :=
      ((kktMatrix_mulVec_sumElim_iff_ring B (-Aᵀ) 0 0 p lam).mpr hSystem).trans
        (by
          funext i
          cases i <;> rfl)
    have hKKTInj : Function.Injective (kktMatrix B (-Aᵀ)).mulVec :=
      (Matrix.mulVec_injective_iff_isUnit).2 hKKT
    have hPairZero : Sum.elim p lam = 0 := hKKTInj (by simpa using hKernel)
    have hpZero : p = 0 := by
      exact funext fun i ↦ congrFun hPairZero (Sum.inl i)
    have hZInj : Function.Injective Z.mulVec :=
      IsReducedNullMatrix.injective_mulVec_of_rank_eq A Z hA hZ
    have huEqZero : u = 0 := hZInj (by simpa [p] using hpZero)
    simpa [u] using sub_eq_zero.mp huEqZero
  · intro hReduced
    apply (Matrix.mulVec_injective_iff_isUnit).mp
    intro y₁ y₂ hy
    let y : Sum (Fin n) (Fin m) → 𝕜 := y₁ - y₂
    have hyZero : (kktMatrix B (-Aᵀ)).mulVec y = 0 := by
      simp [y, Matrix.mulVec_sub, hy]
    let p : Fin n → 𝕜 := y ∘ Sum.inl
    let lam : Fin m → 𝕜 := y ∘ Sum.inr
    have hyDecomp : y = Sum.elim p lam := by
      funext i
      cases i <;> rfl
    have hBlock : (kktMatrix B (-Aᵀ)).mulVec (Sum.elim p lam) =
        Sum.elim (0 : Fin n → 𝕜) (0 : Fin m → 𝕜) := by
      rw [← hyDecomp, hyZero]
      funext i
      cases i <;> rfl
    have hSystem := (kktMatrix_mulVec_sumElim_iff_ring B (-Aᵀ) 0 0 p lam).mp hBlock
    have hPrimal : B.mulVec p + Aᵀ.mulVec lam = 0 := by
      simpa only [Matrix.neg_mulVec, sub_neg_eq_add] using hSystem.primal_eq
    have hDual : A.mulVec p = 0 := by
      simpa only [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mulVec,
        neg_neg] using hSystem.dual_eq
    obtain ⟨u, hu⟩ := hZ.eq_mulVec p (by simpa only [Matrix.transpose_transpose] using hDual)
    have hAZ : A * Z = 0 := by
      simpa only [Matrix.transpose_transpose] using transpose_mul_reducedBasis_eq_zero Aᵀ Z hZ
    have hZAT : Zᵀ * Aᵀ = 0 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hAZ
    have hCompressed : (Zᵀ * B * Z).mulVec u = 0 := by
      -- Compress the primal block by `Zᵀ` and eliminate the mixed term with `Zᵀ Aᵀ = 0`.
      calc
        (Zᵀ * B * Z).mulVec u = Zᵀ.mulVec (B.mulVec (Z.mulVec u)) := by
          rw [Matrix.mul_assoc]
          simp [Matrix.mulVec_mulVec]
        _ = Zᵀ.mulVec (B.mulVec p) := by simp [hu]
        _ = Zᵀ.mulVec (-(Aᵀ.mulVec lam)) := by
          rw [eq_neg_of_add_eq_zero_left hPrimal]
        _ = -(Zᵀ.mulVec (Aᵀ.mulVec lam)) := by
          rw [Matrix.mulVec_neg]
        _ = -((Zᵀ * Aᵀ).mulVec lam) := by
          simp [Matrix.mulVec_mulVec]
        _ = 0 := by simp [hZAT]
    have hReducedInj : Function.Injective (Zᵀ * B * Z).mulVec :=
      (Matrix.mulVec_injective_iff_isUnit).2 hReduced
    have huZero : u = 0 := hReducedInj (by simpa using hCompressed)
    have hpZero : p = 0 := by
      simpa [huZero] using hu.symm
    have hAtransInj : Function.Injective Aᵀ.mulVec := by
      apply (Matrix.mulVec_injective_iff_rank_eq_card Aᵀ).mpr
      simpa only [Matrix.rank_transpose, Fintype.card_fin] using hA
    have hLamZero : lam = 0 := by
      apply hAtransInj
      simpa [hpZero] using hPrimal
    have hyEqZero : y = 0 := by
      calc
        y = Sum.elim p lam := hyDecomp
        _ = 0 := by
          funext i
          cases i <;> simp [hpZero, hLamZero]
    exact sub_eq_zero.mp (by simpa [y] using hyEqZero)

end

/-- Full column rank of `A` and a positive-definite reduced Hessian on the null space of
`Aᵀ` force every vector in the kernel of the KKT matrix to vanish. -/
private lemma eq_zero_of_kktMatrix_mulVec_eq_zero
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (hA : Function.Injective A.mulVec) (hZ : IsReducedNullMatrix A Z)
    (hReduced : (Z.transpose * G * Z).PosDef)
    {y : Sum (Fin n) (Fin m) → ℝ} (hy : (kktMatrix G A).mulVec y = 0) :
    y = 0 := by
  let p : Fin n → ℝ := y ∘ Sum.inl
  let v : Fin m → ℝ := y ∘ Sum.inr
  have hy_decomp : y = Sum.elim p v := by
    funext i
    cases i <;> simp [p, v]
  have hy_block : (kktMatrix G A).mulVec (Sum.elim p v) =
      Sum.elim (0 : Fin n → ℝ) (0 : Fin m → ℝ) := by
    calc
      (kktMatrix G A).mulVec (Sum.elim p v) = (kktMatrix G A).mulVec y := by
        rw [← hy_decomp]
      _ = 0 := hy
      _ = Sum.elim (0 : Fin n → ℝ) (0 : Fin m → ℝ) := by
        funext i
        cases i <;> rfl
  have hSystem : SatisfiesEqualityConstrainedQpKKTSystem G A 0 0 p v :=
    (kktMatrix_mulVec_sumElim_iff G A 0 0 p v).1 hy_block
  have hp_mem_ker : A.transpose.mulVec p = 0 := by
    -- Read off the dual block equation `-Aᵀ p = 0`.
    simpa using hSystem.dual_eq
  obtain ⟨u, hu⟩ := hZ.eq_mulVec p hp_mem_ker
  have hPrimal : G.mulVec p = A.mulVec v := sub_eq_zero.mp hSystem.primal_eq
  have hATZ : A.transpose * Z = 0 := transpose_mul_reducedBasis_eq_zero A Z hZ
  have hZTA : Z.transpose * A = 0 := by
    -- Transpose the previous identity to obtain the orthogonality rewrite `Zᵀ A = 0`.
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hATZ
  have hCompressed : (Z.transpose * G * Z).mulVec u = 0 := by
    -- Compress the primal equation by `Zᵀ` and eliminate the constraint term using `Zᵀ A = 0`.
    calc
      (Z.transpose * G * Z).mulVec u = Z.transpose.mulVec (G.mulVec (Z.mulVec u)) := by
        rw [Matrix.mul_assoc]
        simp [Matrix.mulVec_mulVec]
      _ = Z.transpose.mulVec (G.mulVec p) := by simp [hu]
      _ = Z.transpose.mulVec (A.mulVec v) := by rw [hPrimal]
      _ = (Z.transpose * A).mulVec v := by simp [Matrix.mulVec_mulVec]
      _ = 0 := by simp [hZTA]
  have hReducedInj : Function.Injective (Z.transpose * G * Z).mulVec :=
    Matrix.mulVec_injective_of_isUnit hReduced.isUnit
  have hu_zero : u = 0 := hReducedInj (by simpa using hCompressed)
  have hp_zero : p = 0 := by
    -- The reduced coordinates vanish, so the primal component vanishes as well.
    simpa [hu_zero] using hu.symm
  have hAv_zero : A.mulVec v = 0 := by
    -- Substitute `p = 0` back into the primal equation.
    simpa [hp_zero] using hPrimal.symm
  have hv_zero : v = 0 := hA (by simpa using hAv_zero)
  calc
    y = Sum.elim p v := hy_decomp
    _ = 0 := by
      funext i
      cases i <;> simp [hp_zero, hv_zero]

/-- If `A` has full column rank, `Z` spans `ker Aᵀ`, and the
reduced Hessian `Zᵀ G Z` is positive definite, then the KKT matrix `kktMatrix G A` is
nonsingular. -/
theorem kktMatrix_isUnit_of_reducedHessian_posDef
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (hA : Function.Injective A.mulVec) (hZ : IsReducedNullMatrix A Z)
    (hReduced : (Z.transpose * G * Z).PosDef) :
    IsUnit (kktMatrix G A) := by
  -- The trivial kernel implies injectivity of the KKT matrix.
  apply (Matrix.mulVec_injective_iff_isUnit).mp
  intro y₁ y₂ hEq
  have hSub : (kktMatrix G A).mulVec (y₁ - y₂) = 0 := by
    rw [Matrix.mulVec_sub, hEq, sub_self]
  have hZero : y₁ - y₂ = 0 :=
    eq_zero_of_kktMatrix_mulVec_eq_zero G A Z hA hZ hReduced hSub
  exact sub_eq_zero.mp hZero

/-- If the real constraint matrix `A` has full column rank, the range of `Z` equals
`ker Aᵀ`, and the reduced Hessian `Zᵀ G Z` is positive definite, then the signed KKT
matrix `[[G, -A], [-Aᵀ, 0]]` is nonsingular. -/
theorem kktMatrix_isUnit_of_rank_eq_of_reducedHessian_posDef
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (hA : Matrix.rank A = m) (hZ : IsReducedNullMatrix A Z)
    (hReduced : (Z.transpose * G * Z).PosDef) :
    IsUnit (kktMatrix G A) := by
  have hInjective : Function.Injective A.mulVec :=
    (Matrix.mulVec_injective_iff_rank_eq_card A).mpr (by simpa only [Fintype.card_fin] using hA)
  exact kktMatrix_isUnit_of_reducedHessian_posDef G A Z hInjective hZ hReduced

/-- If the signed KKT matrix is invertible, every pair of right-hand sides determines a
unique primal point and multiplier satisfying the two block equations. -/
theorem existsUnique_kktPair_of_isUnit {R : Type*} [CommRing R]
    (G : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin n) (Fin m) R)
    (rhs₁ : Fin n → R) (rhs₂ : Fin m → R) (hKKTUnit : IsUnit (kktMatrix G A)) :
    ∃! xLambda : (Fin n → R) × (Fin m → R),
      SatisfiesEqualityConstrainedQpKKTSystem G A rhs₁ rhs₂ xLambda.1 xLambda.2 := by
  have hSurj : Function.Surjective (kktMatrix G A).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hKKTUnit
  obtain ⟨y, hy⟩ := hSurj (Sum.elim rhs₁ rhs₂)
  let x : Fin n → R := y ∘ Sum.inl
  let lam : Fin m → R := y ∘ Sum.inr
  have hy_decomp : y = Sum.elim x lam := by
    funext i
    cases i <;> simp [x, lam]
  have hy_block : (kktMatrix G A).mulVec (Sum.elim x lam) = Sum.elim rhs₁ rhs₂ := by
    calc
      (kktMatrix G A).mulVec (Sum.elim x lam) = (kktMatrix G A).mulVec y := by
        rw [← hy_decomp]
      _ = Sum.elim rhs₁ rhs₂ := hy
  have hSystem : SatisfiesEqualityConstrainedQpKKTSystem G A rhs₁ rhs₂ x lam :=
    SatisfiesEqualityConstrainedQpKKTSystem.ofMulVecEq G A rhs₁ rhs₂ x lam hy_block
  refine ⟨(x, lam), hSystem, ?_⟩
  intro xLambda hOther
  have hInj : Function.Injective (kktMatrix G A).mulVec :=
    Matrix.mulVec_injective_of_isUnit hKKTUnit
  have hOther_block :
      (kktMatrix G A).mulVec (Sum.elim xLambda.1 xLambda.2) = Sum.elim rhs₁ rhs₂ :=
    (kktMatrix_mulVec_sumElim_iff_ring G A rhs₁ rhs₂ xLambda.1 xLambda.2).2 hOther
  have hVecEq : Sum.elim xLambda.1 xLambda.2 = y := by
    -- Injectivity of the same KKT map upgrades equality of right-hand sides to equality of pairs.
    exact hInj (hOther_block.trans hy.symm)
  have hx_eq : xLambda.1 = x := by
    funext i
    simpa [x] using congrFun hVecEq (Sum.inl i)
  have hlam_eq : xLambda.2 = lam := by
    funext i
    simpa [lam] using congrFun hVecEq (Sum.inr i)
  exact Prod.ext hx_eq hlam_eq

/-- For a linear term `g` and constraint target `b`, the equality-constrained quadratic
program has a unique KKT pair with right-hand sides `(-g, -b)` if `A` has full column rank
and the reduced Hessian `Zᵀ G Z` is positive definite for a matrix `Z` spanning `ker Aᵀ`. -/
theorem existsUnique_kktPair_of_reducedHessian_posDef
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (g : Fin n → ℝ) (b : Fin m → ℝ)
    (hA : Function.Injective A.mulVec) (hZ : IsReducedNullMatrix A Z)
    (hReduced : (Z.transpose * G * Z).PosDef) :
    ∃! xLambda : (Fin n → ℝ) × (Fin m → ℝ),
      SatisfiesEqualityConstrainedQpKKTSystem G A (-g) (-b) xLambda.1 xLambda.2 :=
  existsUnique_kktPair_of_isUnit G A (-g) (-b)
    (kktMatrix_isUnit_of_reducedHessian_posDef G A Z hA hZ hReduced)

/-- The `U` block of the inverse KKT matrix, from primal right-hand sides to primal variables. -/
@[expose] def kktInverseU
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((kktMatrix G A)⁻¹).toBlocks₁₁

/-- The `W` block of the inverse KKT matrix, from dual right-hand sides to primal variables. -/
@[expose] def kktInverseW
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  ((kktMatrix G A)⁻¹).toBlocks₁₂

/-- The `T` block of the inverse KKT matrix, from dual right-hand sides to multipliers. -/
@[expose] def kktInverseT
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ((kktMatrix G A)⁻¹).toBlocks₂₂

/-- If the real Hessian `G` is positive definite and `A` has full column rank, then the
Schur factor `Aᵀ G⁻¹ A` is positive definite. -/
theorem kktSchurFactor_posDef
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (hG : G.PosDef) (hA : Matrix.rank A = m) :
    (A.transpose * G⁻¹ * A).PosDef := by
  have hInjective : Function.Injective A.mulVec :=
    (Matrix.mulVec_injective_iff_rank_eq_card A).mpr (by simpa only [Fintype.card_fin] using hA)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hG.inv.conjTranspose_mul_mul_same (B := A) hInjective

/-- If `G` and the Schur factor `Aᵀ G⁻¹ A` are units, the inverse of the signed KKT matrix
is given by the four Schur-complement blocks. -/
theorem kktMatrix_inv_eq_schur_blocks_of_isUnit {R : Type*} [CommRing R]
    (G : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin n) (Fin m) R)
    (hG : IsUnit G) (hSchur : IsUnit (A.transpose * G⁻¹ * A)) :
    (kktMatrix G A)⁻¹ =
      Matrix.fromBlocks
        (G⁻¹ - G⁻¹ * A * (A.transpose * G⁻¹ * A)⁻¹ * A.transpose * G⁻¹)
        (-(G⁻¹ * A * (A.transpose * G⁻¹ * A)⁻¹))
        (-((A.transpose * G⁻¹ * A)⁻¹ * A.transpose * G⁻¹))
        (-((A.transpose * G⁻¹ * A)⁻¹)) := by
  -- The block inverse formula requires Invertible evidence for its invOf terms.
  let _ : Invertible G := hG.invertible
  have hComplement : (0 - (-A.transpose) * ⅟G * (-A)) = -(A.transpose * G⁻¹ * A) := by
    simp only [Matrix.invOf_eq_nonsing_inv, Matrix.neg_mul, Matrix.mul_neg, neg_neg, zero_sub]
  let _ : Invertible (0 - (-A.transpose) * ⅟G * (-A)) :=
    (hComplement.symm ▸ hSchur.neg).invertible
  let _ : Invertible (Matrix.fromBlocks G (-A) (-A.transpose) (0 : Matrix (Fin m) (Fin m) R)) :=
    Matrix.fromBlocks₁₁Invertible G (-A) (-A.transpose) 0
  let _ : Invertible (A.transpose * G⁻¹ * A) := hSchur.invertible
  let _ : Invertible (-(A.transpose * G⁻¹ * A)) := hSchur.neg.invertible
  have hNegInv : (-(A.transpose * G⁻¹ * A))⁻¹ = -((A.transpose * G⁻¹ * A)⁻¹) := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using invOf_neg (A.transpose * G⁻¹ * A)
  rw [kktMatrix_eq]
  simpa only [Matrix.invOf_eq_nonsing_inv, Matrix.neg_mul, Matrix.mul_neg, neg_neg, zero_sub,
    hNegInv, sub_eq_add_neg, zero_add] using
      Matrix.invOf_fromBlocks₁₁_eq G (-A) (-A.transpose) (0 : Matrix (Fin m) (Fin m) R)

/-- If the real Hessian `G` is positive definite and `A` has full column rank, the inverse
of the signed KKT matrix is given by the four Schur-complement blocks. -/
theorem kktMatrix_inv_eq_schur_blocks
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (hG : G.PosDef) (hA : Matrix.rank A = m) :
    (kktMatrix G A)⁻¹ =
      Matrix.fromBlocks
        (G⁻¹ - G⁻¹ * A * (A.transpose * G⁻¹ * A)⁻¹ * A.transpose * G⁻¹)
        (-(G⁻¹ * A * (A.transpose * G⁻¹ * A)⁻¹))
        (-((A.transpose * G⁻¹ * A)⁻¹ * A.transpose * G⁻¹))
        (-((A.transpose * G⁻¹ * A)⁻¹)) :=
  kktMatrix_inv_eq_schur_blocks_of_isUnit G A hG.isUnit (kktSchurFactor_posDef G A hG hA).isUnit

/-- For a positive-definite real Hessian `G` and a full-column-rank constraint matrix `A`,
the primal-to-primal inverse KKT block is `G⁻¹ - G⁻¹ A (Aᵀ G⁻¹ A)⁻¹ Aᵀ G⁻¹`. -/
theorem kktInverseU_eq
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (hG : G.PosDef) (hA : Matrix.rank A = m) :
    kktInverseU G A = G⁻¹ - G⁻¹ * A * (A.transpose * G⁻¹ * A)⁻¹ * A.transpose * G⁻¹ := by
  simpa only [kktInverseU, Matrix.toBlocks_fromBlocks₁₁] using
    congrArg Matrix.toBlocks₁₁ (kktMatrix_inv_eq_schur_blocks G A hG hA)

/-- For a positive-definite real Hessian `G` and a full-column-rank constraint matrix `A`,
the dual-to-primal inverse KKT block is `-G⁻¹ A (Aᵀ G⁻¹ A)⁻¹`. -/
theorem kktInverseW_eq
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (hG : G.PosDef) (hA : Matrix.rank A = m) :
    kktInverseW G A = -(G⁻¹ * A * (A.transpose * G⁻¹ * A)⁻¹) := by
  simpa only [kktInverseW, Matrix.toBlocks_fromBlocks₁₂] using
    congrArg Matrix.toBlocks₁₂ (kktMatrix_inv_eq_schur_blocks G A hG hA)

/-- For a positive-definite real Hessian `G` and a full-column-rank constraint matrix `A`,
the dual-to-dual inverse KKT block is `-(Aᵀ G⁻¹ A)⁻¹`. -/
theorem kktInverseT_eq
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (hG : G.PosDef) (hA : Matrix.rank A = m) :
    kktInverseT G A = -((A.transpose * G⁻¹ * A)⁻¹) := by
  simpa only [kktInverseT, Matrix.toBlocks_fromBlocks₂₂] using
    congrArg Matrix.toBlocks₂₂ (kktMatrix_inv_eq_schur_blocks G A hG hA)

namespace EqualityConstrained

/-- The reduced-Hessian correction defines the linear operator
`P = I - G Z (Zᵀ G Z)⁻¹ Zᵀ` for a real Hessian `G` and a matrix of reduced directions `Z`. -/
@[expose] def reducedProjection
    (G : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - G * Z * (Zᵀ * G * Z)⁻¹ * Zᵀ

/-- The reduced projection is the identity minus the correction `G Z (Zᵀ G Z)⁻¹ Zᵀ`. -/
theorem reducedProjection_eq (G : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ) :
    reducedProjection G Z = 1 - G * Z * (Zᵀ * G * Z)⁻¹ * Zᵀ := rfl

/-- When `A` is injective and the Hessian reduced to `ker Aᵀ` is positive definite,
the inverse KKT matrix sends each block right-hand side to a pair satisfying the KKT equations. -/
private lemma inverse_kkt_pair_satisfies_rhs
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (rhs₁ : Fin n → ℝ) (rhs₂ : Fin m → ℝ)
    (hA : Function.Injective A.mulVec) (hZ : IsReducedNullMatrix A Z)
    (hReduced : (Zᵀ * G * Z).PosDef) :
    let y := (kktMatrix G A)⁻¹.mulVec (Sum.elim rhs₁ rhs₂)
    SatisfiesEqualityConstrainedQpKKTSystem G A rhs₁ rhs₂ (y ∘ Sum.inl) (y ∘ Sum.inr) := by
  let y := (kktMatrix G A)⁻¹.mulVec (Sum.elim rhs₁ rhs₂)
  have hKKTUnit : IsUnit (kktMatrix G A) :=
    kktMatrix_isUnit_of_reducedHessian_posDef G A Z hA hZ hReduced
  have hKKTDet : IsUnit (kktMatrix G A).det :=
    (kktMatrix G A).isUnit_iff_isUnit_det.mp hKKTUnit
  have hy_decomp : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) := by
    funext i
    cases i <;> rfl
  have hy_block :
      (kktMatrix G A).mulVec y = Sum.elim rhs₁ rhs₂ := by
    -- The inverse KKT operator sends the requested right-hand side back to a genuine KKT pair.
    calc
      (kktMatrix G A).mulVec y =
          (kktMatrix G A).mulVec ((kktMatrix G A)⁻¹.mulVec (Sum.elim rhs₁ rhs₂)) := by
            rfl
      _ = ((kktMatrix G A) * (kktMatrix G A)⁻¹).mulVec (Sum.elim rhs₁ rhs₂) := by
            exact Matrix.mulVec_mulVec
              (Sum.elim rhs₁ rhs₂) (kktMatrix G A) (kktMatrix G A)⁻¹
      _ = Sum.elim rhs₁ rhs₂ := by
            rw [Matrix.mul_nonsing_inv (kktMatrix G A) hKKTDet]
            simp
  have hy_block' :
      (kktMatrix G A).mulVec (Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr)) = Sum.elim rhs₁ rhs₂ := by
    rw [← hy_decomp]
    exact hy_block
  exact (kktMatrix_mulVec_sumElim_iff G A rhs₁ rhs₂ (y ∘ Sum.inl) (y ∘ Sum.inr)).1 hy_block'

/-- With zero dual right-hand side and a positive-definite Hessian on the reduced coordinates,
the primal component is obtained by solving the reduced system in `ker Aᵀ`. -/
private lemma primal_solution_of_zero_dual_rhs_eq_nullspace_formula
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (hZ : IsReducedNullMatrix A Z) (hReduced : (Zᵀ * G * Z).PosDef)
    {p : Fin n → ℝ} {x : Fin n → ℝ} {lam : Fin m → ℝ}
    (hSystem : SatisfiesEqualityConstrainedQpKKTSystem G A p 0 x lam) :
    x = (Z * (Zᵀ * G * Z)⁻¹ * Zᵀ).mulVec p := by
  have hx_mem_ker : Aᵀ.mulVec x = 0 := by
    -- The zero dual right-hand side means the primal variable already lies in `ker Aᵀ`.
    simpa using hSystem.dual_eq
  obtain ⟨u, hu⟩ := hZ.eq_mulVec x hx_mem_ker
  have hPrimal : G.mulVec x = p + A.mulVec lam := sub_eq_iff_eq_add.mp hSystem.primal_eq
  have hATZ : Aᵀ * Z = 0 := transpose_mul_reducedBasis_eq_zero A Z hZ
  have hZTA : Zᵀ * A = 0 := by
    -- Transposing `Aᵀ Z = 0` gives the orthogonality identity `Zᵀ A = 0`.
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hATZ
  have hCompressed : (Zᵀ * G * Z).mulVec u = Zᵀ.mulVec p := by
    -- Compress the primal equation through `Zᵀ` and eliminate the multiplier term by `Zᵀ A = 0`.
    calc
      (Zᵀ * G * Z).mulVec u = Zᵀ.mulVec (G.mulVec (Z.mulVec u)) := by
        rw [Matrix.mul_assoc]
        rw [← Matrix.mulVec_mulVec u Zᵀ (G * Z)]
        congr 1
        symm
        exact Matrix.mulVec_mulVec u G Z
      _ = Zᵀ.mulVec (G.mulVec x) := by rw [hu]
      _ = Zᵀ.mulVec (p + A.mulVec lam) := by rw [hPrimal]
      _ = Zᵀ.mulVec p + Zᵀ.mulVec (A.mulVec lam) := by rw [Matrix.mulVec_add]
      _ = Zᵀ.mulVec p + (Zᵀ * A).mulVec lam := by
            rw [← Matrix.mulVec_mulVec lam Zᵀ A]
      _ = Zᵀ.mulVec p := by simp [hZTA]
  have hReducedDet : IsUnit (Zᵀ * G * Z).det :=
    (Zᵀ * G * Z).isUnit_iff_isUnit_det.mp hReduced.isUnit
  have hCompressedCandidate :
      (Zᵀ * G * Z).mulVec ((Zᵀ * G * Z)⁻¹.mulVec (Zᵀ.mulVec p)) = Zᵀ.mulVec p := by
    -- Inverting the reduced Hessian solves the compressed reduced-space equation for `u`.
    calc
      (Zᵀ * G * Z).mulVec ((Zᵀ * G * Z)⁻¹.mulVec (Zᵀ.mulVec p)) =
          ((Zᵀ * G * Z) * (Zᵀ * G * Z)⁻¹).mulVec (Zᵀ.mulVec p) := by
            exact Matrix.mulVec_mulVec
              (Zᵀ.mulVec p) (Zᵀ * G * Z) ((Zᵀ * G * Z)⁻¹)
      _ = Zᵀ.mulVec p := by
            rw [Matrix.mul_nonsing_inv (Zᵀ * G * Z) hReducedDet]
            simp
  have hReducedInj : Function.Injective (Zᵀ * G * Z).mulVec :=
    Matrix.mulVec_injective_of_isUnit hReduced.isUnit
  have hu_formula : u = (Zᵀ * G * Z)⁻¹.mulVec (Zᵀ.mulVec p) :=
    hReducedInj (hCompressed.trans hCompressedCandidate.symm)
  -- Substitute the reduced coordinates back into `x = Z u`.
  calc
    x = Z.mulVec u := hu.symm
    _ = Z.mulVec ((Zᵀ * G * Z)⁻¹.mulVec (Zᵀ.mulVec p)) := by rw [hu_formula]
    _ = (Z * (Zᵀ * G * Z)⁻¹).mulVec (Zᵀ.mulVec p) := by
          exact Matrix.mulVec_mulVec
            (Zᵀ.mulVec p) Z ((Zᵀ * G * Z)⁻¹)
    _ = (Z * (Zᵀ * G * Z)⁻¹ * Zᵀ).mulVec p :=
          Matrix.mulVec_mulVec p (Z * (Zᵀ * G * Z)⁻¹) Zᵀ

/-- For a pure primal right-hand side, the primal component of the inverse KKT action
is the action of the `U` block. -/
private lemma inverse_pure_primal_primal_component_eq_u_block
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (p : Fin n → ℝ) :
    (((kktMatrix G A)⁻¹).mulVec (Sum.elim p 0)) ∘ Sum.inl = (kktInverseU G A).mulVec p := by
  let K := (kktMatrix G A)⁻¹
  have h := Matrix.fromBlocks_mulVec K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₂₁ K.toBlocks₂₂
    (Sum.elim p 0)
  rw [Matrix.fromBlocks_toBlocks] at h
  have hPrimal : Sum.elim p (0 : Fin m → ℝ) ∘ Sum.inl = p := rfl
  have hDual : Sum.elim p (0 : Fin m → ℝ) ∘ Sum.inr = 0 := rfl
  rw [hPrimal, hDual] at h
  have hBlock : K.mulVec (Sum.elim p 0) ∘ Sum.inl =
      K.toBlocks₁₁.mulVec p + K.toBlocks₁₂.mulVec 0 :=
    congrArg (fun v => v ∘ Sum.inl) h
  simpa only [Matrix.mulVec_zero, add_zero, K, kktInverseU] using hBlock

/-- The `U` block acts on a primal right-hand side by the reduced-space null-space formula
when `A` is injective and the reduced Hessian is positive definite. -/
private lemma kkt_inverse_u_mulVec_eq_nullspace_formula
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (hA : Function.Injective A.mulVec) (hZ : IsReducedNullMatrix A Z)
    (hReduced : (Zᵀ * G * Z).PosDef)
    (p : Fin n → ℝ) :
    (kktInverseU G A).mulVec p = (Z * (Zᵀ * G * Z)⁻¹ * Zᵀ).mulVec p := by
  let y := ((kktMatrix G A)⁻¹).mulVec (Sum.elim p 0)
  have hSystem :
      SatisfiesEqualityConstrainedQpKKTSystem G A p 0 (y ∘ Sum.inl) (y ∘ Sum.inr) :=
    inverse_kkt_pair_satisfies_rhs G A Z p 0 hA hZ hReduced
  have hPrimal :
      y ∘ Sum.inl = (Z * (Zᵀ * G * Z)⁻¹ * Zᵀ).mulVec p :=
    primal_solution_of_zero_dual_rhs_eq_nullspace_formula G A Z hZ hReduced hSystem
  -- Read the inverse-generated KKT pair through the `U` block, then apply the reduced-space
  -- formula for zero dual right-hand side.
  calc
    (kktInverseU G A).mulVec p = y ∘ Sum.inl := by
      simpa [y] using (inverse_pure_primal_primal_component_eq_u_block G A p).symm
    _ = (Z * (Zᵀ * G * Z)⁻¹ * Zᵀ).mulVec p := hPrimal

/-- For an injective constraint matrix `A`, a symmetric Hessian `G`, and a matrix `Z`
with range `ker Aᵀ` and positive-definite reduced Hessian, the primal-to-primal inverse KKT
block is `Z (Zᵀ G Z)⁻¹ Zᵀ`. -/
theorem kktInverseU_eq_reduced
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (hA : Function.Injective A.mulVec) (hGsym : G.IsSymm)
    (hZ : IsReducedNullMatrix A Z) (hReduced : (Zᵀ * G * Z).PosDef) :
    kktInverseU G A = Z * (Zᵀ * G * Z)⁻¹ * Zᵀ := by
  -- Compare the `U` block and the reduced-space operator on basis vectors of the primal space.
  exact Matrix.ext_of_mulVec_single fun j =>
    kkt_inverse_u_mulVec_eq_nullspace_formula G A Z hA hZ hReduced (Pi.single j 1)

/-- If `G` is symmetric and `Zᵀ G Z` is positive definite, the transpose of the reduced
projection is `I - Z (Zᵀ G Z)⁻¹ Zᵀ G`. -/
theorem reducedProjection_transpose_eq
    (G : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ) (hGsym : G.IsSymm)
    (hReduced : (Zᵀ * G * Z).PosDef) :
    (reducedProjection G Z)ᵀ = 1 - (Z * (Zᵀ * G * Z)⁻¹ * Zᵀ) * G := by
  set M : Matrix (Fin k) (Fin k) ℝ := Zᵀ * G * Z with hMDef
  have hMSymm : M.IsSymm := by
    simpa [hMDef] using hReduced.isHermitian
  -- Normalize the transpose of the projector using symmetry of `G` and of the reduced Hessian.
  calc
    (reducedProjection G Z)ᵀ = (1 - G * Z * M⁻¹ * Zᵀ)ᵀ := by
      rw [reducedProjection_eq, hMDef]
    _ = 1 - (Zᵀ)ᵀ * (M⁻¹)ᵀ * Zᵀ * Gᵀ := by
          simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 - Z * M⁻¹ * Zᵀ * G := by
          simp [hGsym.eq, (Matrix.IsSymm.inv hMSymm).eq, Matrix.mul_assoc]
    _ = 1 - (Z * M⁻¹ * Zᵀ) * G := by simp [Matrix.mul_assoc]
    _ = 1 - (Z * (Zᵀ * G * Z)⁻¹ * Zᵀ) * G := by rw [hMDef]

/-- If `G` is symmetric and the reduced Hessian is positive definite, the transpose of
the reduced projection annihilates the columns of `Z`. -/
theorem reducedProjection_transpose_mul_eq_zero
    (G : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ) (hGsym : G.IsSymm)
    (hReduced : (Zᵀ * G * Z).PosDef) :
    (reducedProjection G Z)ᵀ * Z = 0 := by
  set M : Matrix (Fin k) (Fin k) ℝ := Zᵀ * G * Z with hM
  have hMDet : IsUnit M.det := by
    have hMPos : M.PosDef := by simpa [hM] using hReduced
    exact M.isUnit_iff_isUnit_det.mp hMPos.isUnit
  -- Rewrite `Pᵀ Z` into `Z - Z M⁻¹ M` and cancel the reduced Hessian.
  calc
    (reducedProjection G Z)ᵀ * Z = (1 - (Z * M⁻¹ * Zᵀ) * G) * Z := by
      rw [reducedProjection_transpose_eq G Z hGsym hReduced, hM]
    _ = Z - Z * M⁻¹ * (Zᵀ * G * Z) := by
      simp [Matrix.sub_mul, Matrix.mul_assoc]
    _ = Z - Z := by
      rw [hM, Matrix.nonsing_inv_mul_cancel_right M Z hMDet]
    _ = 0 := sub_self Z

/-- For symmetric `G` and positive-definite `Zᵀ G Z`, if the range of `Z` is `ker Aᵀ`
and `Y` is a right inverse of `Aᵀ`, then `Pᵀ Y Aᵀ = Pᵀ` for the reduced projection `P`. -/
theorem reducedProjection_transpose_mul_rightInverse
    (G : Matrix (Fin n) (Fin n) ℝ) (A Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ)
    (hGsym : G.IsSymm) (hY : Aᵀ * Y = 1) (hZ : IsReducedNullMatrix A Z)
    (hReduced : (Zᵀ * G * Z).PosDef) :
    (reducedProjection G Z)ᵀ * Y * Aᵀ = (reducedProjection G Z)ᵀ := by
  have hResidual :
      (reducedProjection G Z)ᵀ * ((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Aᵀ) = 0 := by
    ext i j
    let e : Fin n → ℝ := Pi.single j 1
    have hKer :
        Aᵀ.mulVec (((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Aᵀ).mulVec e) = 0 := by
      have hAYResidual : Aᵀ * ((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Aᵀ) = 0 := by
        calc
          Aᵀ * ((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Aᵀ) = Aᵀ - Aᵀ * (Y * Aᵀ) := by
            rw [Matrix.mul_sub, Matrix.mul_one]
          _ = Aᵀ - (Aᵀ * Y) * Aᵀ := by rw [Matrix.mul_assoc]
          _ = Aᵀ - Aᵀ := by rw [hY, Matrix.one_mul]
          _ = 0 := sub_self Aᵀ
      -- Every column of `I - Y Aᵀ` lies in `ker Aᵀ`.
      calc
        Aᵀ.mulVec (((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Aᵀ).mulVec e) =
            (Aᵀ * ((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Aᵀ)).mulVec e := by
              exact Matrix.mulVec_mulVec e Aᵀ ((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Aᵀ)
        _ = 0 := by simp [hAYResidual]
    obtain ⟨u, hu⟩ := hZ.eq_mulVec (((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Aᵀ).mulVec e) hKer
    have hKill :
        (reducedProjection G Z)ᵀ.mulVec (((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Aᵀ).mulVec e) = 0 := by
      -- Reduced-space directions are annihilated by the transpose projector.
      calc
        (reducedProjection G Z)ᵀ.mulVec (((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Aᵀ).mulVec e) =
            (reducedProjection G Z)ᵀ.mulVec (Z.mulVec u) := by rw [hu]
        _ = ((reducedProjection G Z)ᵀ * Z).mulVec u := by
              exact Matrix.mulVec_mulVec u ((reducedProjection G Z)ᵀ) Z
        _ = 0 := by
              simp [reducedProjection_transpose_mul_eq_zero G Z hGsym hReduced]
    have hColumn :
        (((reducedProjection G Z)ᵀ * ((1 : Matrix (Fin n) (Fin n) ℝ) - Y * Aᵀ)).mulVec e) i = 0 := by
      simpa [Matrix.mulVec_mulVec] using congrFun hKill i
    simpa [e, Matrix.mulVec_single_one] using hColumn
  have hResidualExpanded :
      (reducedProjection G Z)ᵀ - (reducedProjection G Z)ᵀ * (Y * Aᵀ) = 0 := by
    simpa [Matrix.mul_sub, Matrix.mul_one] using hResidual
  -- Reassemble `Pᵀ Y Aᵀ` from the vanishing of `Pᵀ (I - Y Aᵀ)`.
  calc
    (reducedProjection G Z)ᵀ * Y * Aᵀ = (reducedProjection G Z)ᵀ * (Y * Aᵀ) := by
      rw [Matrix.mul_assoc]
    _ = (reducedProjection G Z)ᵀ := by
      exact (sub_eq_zero.mp hResidualExpanded).symm

/-- Under the reduced-Hessian hypotheses, the generalized-elimination formulas using
a right inverse of `Aᵀ` give a KKT solution for a pure dual right-hand side. -/
private lemma dual_rhs_solution_has_generalized_elimination_form
    (G : Matrix (Fin n) (Fin n) ℝ) (A Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ)
    (q : Fin m → ℝ)
    (hA : Function.Injective A.mulVec) (hGsym : G.IsSymm) (hY : Aᵀ * Y = 1)
    (hZ : IsReducedNullMatrix A Z) (hReduced : (Zᵀ * G * Z).PosDef) :
    SatisfiesEqualityConstrainedQpKKTSystem G A 0 q
      ((-(reducedProjection G Z)ᵀ * Y).mulVec q)
      ((-Yᵀ * G * (reducedProjection G Z)ᵀ * Y).mulVec q) := by
  let P : Matrix (Fin n) (Fin n) ℝ := reducedProjection G Z
  have hATZ : Aᵀ * Z = 0 := transpose_mul_reducedBasis_eq_zero A Z hZ
  have hATPT : Aᵀ * Pᵀ = Aᵀ := by
    -- The transpose projector preserves every constraint row because its correction term is in
    -- the reduced null space.
    have hCorrection :
        Aᵀ * ((Z * (Zᵀ * G * Z)⁻¹ * Zᵀ) * G) = 0 := by
      calc
        Aᵀ * ((Z * (Zᵀ * G * Z)⁻¹ * Zᵀ) * G) =
            ((Aᵀ * Z) * (Zᵀ * G * Z)⁻¹ * Zᵀ) * G := by
              simp [Matrix.mul_assoc]
        _ = 0 := by simp [hATZ]
    calc
      Aᵀ * Pᵀ = Aᵀ * (1 - (Z * (Zᵀ * G * Z)⁻¹ * Zᵀ) * G) := by
        rw [show P = reducedProjection G Z by rfl, reducedProjection_transpose_eq G Z hGsym hReduced]
      _ = Aᵀ := by
        rw [Matrix.mul_sub, Matrix.mul_one]
        rw [hCorrection]
        simp
  have hATPTY : Aᵀ * Pᵀ * Y = 1 := by
    calc
      Aᵀ * Pᵀ * Y = Aᵀ * Y := by rw [hATPT]
      _ = 1 := hY
  have hAYTP : A * Yᵀ * P = P := by
    -- Transpose the reconstruction identity to move from `Pᵀ` back to `P`.
    have hTranspose :=
      congrArg Matrix.transpose
        (reducedProjection_transpose_mul_rightInverse
          G A Y Z hGsym hY hZ hReduced)
    simpa [P, Matrix.transpose_mul, Matrix.mul_assoc] using hTranspose
  have hPG : P * G = G * Pᵀ := by
    -- Both sides normalize to the same expanded projector-with-Hessian product.
    calc
      P * G = (1 - G * Z * (Zᵀ * G * Z)⁻¹ * Zᵀ) * G := by
        rw [show P = reducedProjection G Z by rfl, reducedProjection_eq]
      _ = G - G * Z * (Zᵀ * G * Z)⁻¹ * Zᵀ * G := by
        simp [Matrix.sub_mul, Matrix.mul_assoc]
      _ = G * (1 - (Z * (Zᵀ * G * Z)⁻¹ * Zᵀ) * G) := by
        rw [Matrix.mul_sub, Matrix.mul_one]
        simp [Matrix.mul_assoc]
      _ = G * Pᵀ := by
        rw [show P = reducedProjection G Z by rfl, reducedProjection_transpose_eq G Z hGsym hReduced]
  have hPrimalBridge : A * Yᵀ * G * Pᵀ * Y = G * Pᵀ * Y := by
    -- Replace `G Pᵀ` by `P G`, use the transposed reconstruction identity, and convert back.
    calc
      A * Yᵀ * G * Pᵀ * Y = A * Yᵀ * (G * Pᵀ) * Y := by
        simp [Matrix.mul_assoc]
      _ = A * Yᵀ * (P * G) * Y := by rw [hPG.symm]
      _ = (A * Yᵀ * P) * G * Y := by
        simp [Matrix.mul_assoc]
      _ = P * G * Y := by rw [hAYTP]
      _ = G * Pᵀ * Y := by
        simpa [Matrix.mul_assoc] using congrArg (fun M => M * Y) hPG
  refine ⟨?_, ?_⟩
  · -- Rewrite the primal block equation into a single matrix identity and close it with the
    -- projector bridge.
    calc
      G.mulVec ((-Pᵀ * Y).mulVec q) - A.mulVec ((-Yᵀ * G * Pᵀ * Y).mulVec q) =
          (G * (-Pᵀ * Y) - A * (-Yᵀ * G * Pᵀ * Y)).mulVec q := by
            rw [Matrix.sub_mulVec]
            simp [Matrix.mulVec_mulVec]
      _ = 0 := by
        have hPrimalMat : G * (-Pᵀ * Y) - A * (-Yᵀ * G * Pᵀ * Y) = 0 := by
          calc
            G * (-Pᵀ * Y) - A * (-Yᵀ * G * Pᵀ * Y) =
                -(G * Pᵀ * Y) + A * Yᵀ * G * Pᵀ * Y := by
                  simp [sub_eq_add_neg, Matrix.mul_assoc]
            _ = -(G * Pᵀ * Y) + G * Pᵀ * Y := by rw [hPrimalBridge]
            _ = 0 := by simp
        rw [hPrimalMat]
        simp
  · -- The dual block equation is exactly `(-Aᵀ) * (-Pᵀ Y) = I`.
    calc
      -Aᵀ.mulVec ((-Pᵀ * Y).mulVec q) = -((Aᵀ * (-Pᵀ * Y)).mulVec q) := by
        rw [← Matrix.mulVec_mulVec q Aᵀ (-Pᵀ * Y)]
      _ = q := by
        have hDualMat : Aᵀ * (-Pᵀ * Y) = -1 := by
          calc
            Aᵀ * (-Pᵀ * Y) = -(Aᵀ * Pᵀ * Y) := by simp [Matrix.mul_assoc]
            _ = -1 := by rw [hATPTY]
        rw [hDualMat]
        simp [Matrix.neg_mulVec]

/-- For a pure dual right-hand side, the primal and multiplier components of the inverse
KKT action are the actions of the `W` and `T` blocks, respectively. -/
private lemma inverse_pure_dual_components_eq_w_t_blocks
    (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (q : Fin m → ℝ) :
    ((((kktMatrix G A)⁻¹).mulVec (Sum.elim 0 q)) ∘ Sum.inl = (kktInverseW G A).mulVec q) ∧
      ((((kktMatrix G A)⁻¹).mulVec (Sum.elim 0 q)) ∘ Sum.inr = (kktInverseT G A).mulVec q) := by
  let K := (kktMatrix G A)⁻¹
  have h := Matrix.fromBlocks_mulVec K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₂₁ K.toBlocks₂₂
    (Sum.elim 0 q)
  rw [Matrix.fromBlocks_toBlocks] at h
  have hPrimal : Sum.elim (0 : Fin n → ℝ) q ∘ Sum.inl = 0 := rfl
  have hDual : Sum.elim (0 : Fin n → ℝ) q ∘ Sum.inr = q := rfl
  rw [hPrimal, hDual] at h
  constructor
  · have hBlock : K.mulVec (Sum.elim 0 q) ∘ Sum.inl =
        K.toBlocks₁₁.mulVec 0 + K.toBlocks₁₂.mulVec q :=
      congrArg (fun v => v ∘ Sum.inl) h
    simpa only [Matrix.mulVec_zero, zero_add, K, kktInverseW] using hBlock
  · have hBlock : K.mulVec (Sum.elim 0 q) ∘ Sum.inr =
        K.toBlocks₂₁.mulVec 0 + K.toBlocks₂₂.mulVec q :=
      congrArg (fun v => v ∘ Sum.inr) h
    simpa only [Matrix.mulVec_zero, zero_add, K, kktInverseT] using hBlock

/-- For an injective constraint matrix, symmetric Hessian, and positive-definite reduced
Hessian on `ker Aᵀ`, the `W` and `T` blocks act on a pure dual right-hand side by the
generalized-elimination formulas using any right inverse of `Aᵀ`. -/
private lemma dual_rhs_inverse_blocks_mulVec_eq_generalized_elimination
    (G : Matrix (Fin n) (Fin n) ℝ) (A Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ)
    (q : Fin m → ℝ)
    (hA : Function.Injective A.mulVec) (hGsym : G.IsSymm) (hY : Aᵀ * Y = 1)
    (hZ : IsReducedNullMatrix A Z) (hReduced : (Zᵀ * G * Z).PosDef) :
    (kktInverseW G A).mulVec q = (-(reducedProjection G Z)ᵀ * Y).mulVec q ∧
      (kktInverseT G A).mulVec q = (-Yᵀ * G * (reducedProjection G Z)ᵀ * Y).mulVec q := by
  let y := ((kktMatrix G A)⁻¹).mulVec (Sum.elim 0 q)
  have hInverse :
      SatisfiesEqualityConstrainedQpKKTSystem G A 0 q (y ∘ Sum.inl) (y ∘ Sum.inr) :=
    inverse_kkt_pair_satisfies_rhs G A Z 0 q hA hZ hReduced
  have hExplicit :
      SatisfiesEqualityConstrainedQpKKTSystem G A 0 q
        ((-(reducedProjection G Z)ᵀ * Y).mulVec q)
        ((-Yᵀ * G * (reducedProjection G Z)ᵀ * Y).mulVec q) :=
    dual_rhs_solution_has_generalized_elimination_form G A Y Z q hA hGsym hY hZ hReduced
  obtain ⟨xLambda, hxLambda, hxUnique⟩ :=
    existsUnique_kktPair_of_isUnit G A 0 q
      (kktMatrix_isUnit_of_reducedHessian_posDef G A Z hA hZ hReduced)
  have hInversePair : (y ∘ Sum.inl, y ∘ Sum.inr) = xLambda := by
    refine hxUnique _ ?_
    simpa using hInverse
  have hExplicitPair :
      (((-(reducedProjection G Z)ᵀ * Y).mulVec q),
        ((-Yᵀ * G * (reducedProjection G Z)ᵀ * Y).mulVec q)) = xLambda := by
    refine hxUnique _ ?_
    simpa using hExplicit
  have hPairEq :
      (y ∘ Sum.inl, y ∘ Sum.inr) =
        (((-(reducedProjection G Z)ᵀ * Y).mulVec q),
          ((-Yᵀ * G * (reducedProjection G Z)ᵀ * Y).mulVec q)) := by
    exact hInversePair.trans hExplicitPair.symm
  have hBlocks := inverse_pure_dual_components_eq_w_t_blocks G A q
  constructor
  · -- Uniqueness identifies the inverse-generated primal component with the generalized
    -- elimination primal formula.
    calc
      (kktInverseW G A).mulVec q = y ∘ Sum.inl := by
        simpa [y] using hBlocks.1.symm
      _ = (-(reducedProjection G Z)ᵀ * Y).mulVec q := by
        simpa using congrArg Prod.fst hPairEq
  · -- The same uniqueness argument identifies the multiplier component.
    calc
      (kktInverseT G A).mulVec q = y ∘ Sum.inr := by
        simpa [y] using hBlocks.2.symm
      _ = (-Yᵀ * G * (reducedProjection G Z)ᵀ * Y).mulVec q := by
        simpa using congrArg Prod.snd hPairEq

/-- For an injective constraint matrix `A`, symmetric Hessian `G`, and positive-definite
reduced Hessian in the coordinates `Z` spanning `ker Aᵀ`, the dual-to-primal inverse KKT
block is `-Pᵀ Y`, where `P` is the reduced projection and `Aᵀ Y = I`. -/
theorem kktInverseW_eq_reduced
    (G : Matrix (Fin n) (Fin n) ℝ) (A Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ)
    (hA : Function.Injective A.mulVec) (hGsym : G.IsSymm) (hY : Aᵀ * Y = 1)
    (hZ : IsReducedNullMatrix A Z) (hReduced : (Zᵀ * G * Z).PosDef) :
    kktInverseW G A = -(reducedProjection G Z)ᵀ * Y := by
  -- Compare the `W` block and the generalized-elimination operator on basis vectors of the
  -- multiplier space.
  exact Matrix.ext_of_mulVec_single fun j =>
    (dual_rhs_inverse_blocks_mulVec_eq_generalized_elimination
      G A Y Z (Pi.single j 1) hA hGsym hY hZ hReduced).1

/-- For an injective constraint matrix `A`, symmetric Hessian `G`, and positive-definite
reduced Hessian in the coordinates `Z` spanning `ker Aᵀ`, the dual-to-multiplier inverse KKT
block is `-Yᵀ G Pᵀ Y`, where `P` is the reduced projection and `Aᵀ Y = I`. -/
theorem kktInverseT_eq_reduced
    (G : Matrix (Fin n) (Fin n) ℝ) (A Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ)
    (hA : Function.Injective A.mulVec) (hGsym : G.IsSymm) (hY : Aᵀ * Y = 1)
    (hZ : IsReducedNullMatrix A Z) (hReduced : (Zᵀ * G * Z).PosDef) :
    kktInverseT G A = -Yᵀ * G * (reducedProjection G Z)ᵀ * Y := by
  -- Compare the `T` block and the generalized-elimination multiplier operator on basis vectors.
  exact Matrix.ext_of_mulVec_single fun j =>
    (dual_rhs_inverse_blocks_mulVec_eq_generalized_elimination
      G A Y Z (Pi.single j 1) hA hGsym hY hZ hReduced).2

end EqualityConstrained
