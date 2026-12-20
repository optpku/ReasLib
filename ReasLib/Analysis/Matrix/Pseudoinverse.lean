/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Diag
public import ReasLib.Analysis.Matrix.EuclideanAction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Prod

/-!
# The Moore–Penrose matrix pseudoinverse

The Moore–Penrose pseudoinverse acts by projecting onto the range of the
matrix and taking the unique preimage orthogonal to its kernel. The module
computes the pseudoinverse of a complex rectangular diagonal matrix by
transposing the diagonal and taking reciprocals of its nonzero entries.
It also proves the transformation rules for left and right unitary factors,
giving the pseudoinverse formula for a singular value decomposition.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapters 1 and 10.
-/

public section

open scoped Matrix

noncomputable section

namespace Matrix

open LinearMap

/-- The Moore-Penrose pseudoinverse matrix obtained from the canonical range-projection
construction, with columns given by the pseudoinverse images of the standard basis vectors
of `EuclideanSpace 𝕜 m`. -/
@[expose] def pseudoinverse {𝕜 m n : Type} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) : Matrix n m 𝕜 :=
  open Classical in
  let T : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m := A.toEuclideanLin
  let K : Submodule 𝕜 (EuclideanSpace 𝕜 n) := T.ker
  fun i j ↦
    let y : T.range := T.range.orthogonalProjectionOnto (EuclideanSpace.single j (1 : 𝕜))
    let hK : IsCompl Kᗮ K := K.isCompl_orthogonal.symm
    ((((kerComplementEquivRange T hK).symm y : Kᗮ) : EuclideanSpace 𝕜 n) i)

scoped postfix:max "⁺" => Matrix.pseudoinverse

/-- The canonical Moore-Penrose pseudoinverse image `A⁺ b` in Euclidean coordinates. -/
@[expose] def pseudoinverseMulVec {𝕜 m n : Type} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) : EuclideanSpace 𝕜 n :=
  open Classical in (A⁺).toEuclideanLin b

/-- Evaluating `Matrix.pseudoinverseMulVec A b` recovers the Euclidean action `A⁺ b`. -/
@[simp] theorem pseudoinverseMulVec_eq_toEuclideanLin_pseudoinverse
    {𝕜 m n : Type} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) :
    open Classical in pseudoinverseMulVec A b = (A⁺).toEuclideanLin b := rfl

/-- A singular value decomposition of `A` is a factorization `A = U * D * Vᴴ` with unitary
factors `U` and `V` and a rectangular-diagonal middle factor `D` whose diagonal entries are
real and nonnegative. -/
@[expose] def IsSingularValueDecomposition {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (U : Matrix (Fin m) (Fin m) ℂ) (D : Matrix (Fin m) (Fin n) ℂ)
    (V : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A = U * D * Vᴴ ∧
    U ∈ unitaryGroup (Fin m) ℂ ∧
    V ∈ unitaryGroup (Fin n) ℂ ∧
    IsRectangularDiagonal D ∧
    ∀ i j, i.1 = j.1 → ∃ σ : ℝ, 0 ≤ σ ∧ D i j = (σ : ℂ)

/-- A zero diagonal entry forces the whole matching row of a
rectangular diagonal matrix to vanish. -/
private lemma row_eq_zero_of_isRectangularDiagonal_zero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) (hD : D j i = 0) :
    ∀ l : Fin n, D j l = 0 := by
  intro l
  by_cases hl : l.1 = j.1
  · -- On the diagonal, the matching column is uniquely determined by the shared index.
    have hli : l = i := Fin.ext (hl.trans hij.symm)
    simpa [hli] using hD
  · -- Off the diagonal, the rectangular-diagonal hypothesis already gives the vanishing.
    exact hdiag j l (by
      intro hjl
      exact hl hjl.symm)

/-- A nonzero diagonal entry gives an explicit preimage of the
corresponding standard basis vector in the range of `D.toEuclideanLin`. -/
private lemma single_mem_range_of_isRectangularDiagonal_nonzero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) (hD : D j i ≠ 0) :
    EuclideanSpace.single j (1 : ℂ) ∈ D.toEuclideanLin.range := by
  refine ⟨EuclideanSpace.single i ((D j i)⁻¹ : ℂ), ?_⟩
  -- The diagonal preimage is the corresponding reciprocal basis vector.
  apply PiLp.ext
  intro k
  change (D *ᵥ Pi.single i ((D j i)⁻¹ : ℂ)) k = Pi.single (M := fun _ : Fin m ↦ ℂ) j 1 k
  rw [Matrix.mulVec_single]
  change D k i * (D j i)⁻¹ = Pi.single (M := fun _ : Fin m ↦ ℂ) j 1 k
  by_cases hk : k = j
  · -- On the matching row, the diagonal entry survives and cancels with its reciprocal.
    subst hk
    simp [hD]
  · by_cases hki : k.1 = i.1
    · -- Any other row with the same index would equal `j`, contradicting `k ≠ j`.
      exact (hk (Fin.ext (hki.trans hij))).elim
    · -- Off the matching row, the rectangular-diagonal hypothesis kills the entry.
      simp [hk, hdiag k i hki]

/-- If the matching diagonal entry vanishes, then the
corresponding standard basis vector is orthogonal to the range of `D.toEuclideanLin`. -/
private lemma single_mem_range_orthogonal_of_isRectangularDiagonal_zero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) (hD : D j i = 0) :
    EuclideanSpace.single j (1 : ℂ) ∈ D.toEuclideanLin.rangeᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  rcases hy with ⟨x, rfl⟩
  -- The whole `j`th row is zero, so every range vector has zero `j`th coordinate.
  have hrow := row_eq_zero_of_isRectangularDiagonal_zero D hdiag hij hD
  have hcoord : (D.toEuclideanLin x) j = 0 := by
    rw [Matrix.toLpLin_apply]
    simp [Matrix.mulVec, dotProduct, hrow]
  -- The basis vector `e_j` is therefore orthogonal to every vector in the range.
  simp [EuclideanSpace.inner_single_right, hcoord]

/-- The ambient orthogonal projection onto the range of a
rectangular diagonal matrix either fixes the matching basis vector or kills it, according to
whether the corresponding diagonal entry is nonzero. -/
private lemma starProjection_single_of_isRectangularDiagonal {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) :
    D.toEuclideanLin.range.starProjection (EuclideanSpace.single j (1 : ℂ)) =
      if D j i = 0 then 0 else EuclideanSpace.single j (1 : ℂ) := by
  by_cases hD : D j i = 0
  · -- In the zero branch, `e_j` is orthogonal to the range, so its projection is `0`.
    have hproj :
        D.toEuclideanLin.range.starProjection (EuclideanSpace.single j (1 : ℂ)) = 0 := by
      apply Submodule.eq_starProjection_of_mem_orthogonal
      · exact zero_mem _
      · simpa using
          single_mem_range_orthogonal_of_isRectangularDiagonal_zero D hdiag hij hD
    simpa [hD] using hproj
  · -- In the nonzero branch, `e_j` already lies in the range, so projection fixes it.
    have hproj :
        D.toEuclideanLin.range.starProjection (EuclideanSpace.single j (1 : ℂ)) =
          EuclideanSpace.single j (1 : ℂ) :=
      (Submodule.starProjection_eq_self_iff
        (K := D.toEuclideanLin.range)).2
        (single_mem_range_of_isRectangularDiagonal_nonzero D hdiag hij hD)
    simpa [hD] using hproj

/-- Once `e_j` lies in the range, the orthogonal projection
onto the range fixes it. -/
private lemma orthogonalProjectionOnto_single_of_isRectangularDiagonal_nonzero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) (hD : D j i ≠ 0) :
    D.toEuclideanLin.range.orthogonalProjectionOnto (EuclideanSpace.single j (1 : ℂ)) =
      ⟨EuclideanSpace.single j (1 : ℂ),
        single_mem_range_of_isRectangularDiagonal_nonzero D hdiag hij hD⟩ := by
  -- This basis vector already lies in the range, so projection fixes it.
  simpa using
    D.toEuclideanLin.range.orthogonalProjectionOnto_mem_subspace_eq_self
      ⟨EuclideanSpace.single j (1 : ℂ),
        single_mem_range_of_isRectangularDiagonal_nonzero D hdiag hij hD⟩

/-- If the matching diagonal entry vanishes, the orthogonal
projection of `e_j` onto the range is zero. -/
private lemma rangeProjection_single_eq_zero_of_diagonal_zero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) (hD : D j i = 0) :
    D.toEuclideanLin.range.orthogonalProjectionOnto (EuclideanSpace.single j (1 : ℂ)) = 0 := by
  -- Orthogonality to the full range forces the range projection to vanish.
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
  exact single_mem_range_orthogonal_of_isRectangularDiagonal_zero D hdiag hij hD

/-- `EuclideanSpace.single` does not depend on which
`DecidableEq` instance on `Fin m` is used to build it. -/
private lemma single_eq_of_decidableEq {m : ℕ} (d₁ d₂ : DecidableEq (Fin m)) (j : Fin m) (c : ℂ) :
    @EuclideanSpace.single (Fin m) ℂ _ d₁ j c = @EuclideanSpace.single (Fin m) ℂ _ d₂ j c := by
  rw [Subsingleton.elim d₁ d₂]

/-- If row `j` has no matching diagonal column at all, then
the range projection of `e_j` is zero. -/
private lemma rangeProjection_single_eq_zero_of_unmatched_row
    {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {j : Fin m} (hnomatch : ¬ ∃ i0 : Fin n, i0.1 = j.1) :
    D.toEuclideanLin.range.orthogonalProjectionOnto (EuclideanSpace.single j (1 : ℂ)) = 0 := by
  -- Show first that the whole row `j` vanishes, so `e_j` is orthogonal to the range.
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
  rw [Submodule.mem_orthogonal]
  intro y hy
  rcases hy with ⟨x, rfl⟩
  have hrow : ∀ l : Fin n, D j l = 0 := by
    intro l
    have hjl : j.1 ≠ l.1 := by
      intro hEq
      exact hnomatch ⟨l, hEq.symm⟩
    exact hdiag j l hjl
  have hcoord : (D.toEuclideanLin x) j = 0 := by
    rw [Matrix.toLpLin_apply]
    simp [Matrix.mulVec, dotProduct, hrow]
  -- Once every range vector has zero `j`-th coordinate, it is orthogonal to `e_j`.
  simp [EuclideanSpace.inner_single_right, hcoord]

/-- `kerComplementEquivRange.symm` is determined by an
explicit preimage once that preimage lies in the chosen kernel complement. -/
private lemma kerComplementEquivRange_symm_eq_of_apply
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace E]
    (T : E →ₗ[ℂ] F) (hK : IsCompl T.kerᗮ T.ker) (y : T.range) (x : E)
    (hx : x ∈ T.kerᗮ) (hTx : T x = (y : F)) :
    ((kerComplementEquivRange T hK).symm y : T.kerᗮ) = ⟨x, hx⟩ := by
  -- Apply the forward equivalence: both sides map to the same range element `y`.
  apply (kerComplementEquivRange T hK).injective
  have hy :
      (kerComplementEquivRange T hK) ((kerComplementEquivRange T hK).symm y) = y :=
    (kerComplementEquivRange T hK).apply_symm_apply y
  have hx' : (kerComplementEquivRange T hK) ⟨x, hx⟩ = y := by
    -- The explicit candidate already has the prescribed image in the range.
    apply Subtype.ext
    exact hTx
  exact hy.trans hx'.symm

/-- A nonzero diagonal entry sends the reciprocal basis vector
to the matching basis vector in the codomain. -/
private lemma toEuclideanLin_single_inv_of_isRectangularDiagonal_nonzero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) (hD : D j i ≠ 0) :
    D.toEuclideanLin (EuclideanSpace.single i ((D j i)⁻¹ : ℂ)) =
      EuclideanSpace.single j (1 : ℂ) := by
  -- The reciprocal basis vector isolates the single nonzero diagonal entry in row `j`.
  apply PiLp.ext
  intro k
  change (D *ᵥ Pi.single i ((D j i)⁻¹ : ℂ)) k = Pi.single (M := fun _ : Fin m ↦ ℂ) j 1 k
  rw [Matrix.mulVec_single]
  change D k i * (D j i)⁻¹ = Pi.single (M := fun _ : Fin m ↦ ℂ) j 1 k
  by_cases hk : k = j
  · -- On the matching row the diagonal entry cancels with its reciprocal.
    subst hk
    simp [hD]
  · by_cases hki : k.1 = i.1
    · -- Another row with the same index would force `k = j`, contradicting `hk`.
      exact (hk (Fin.ext (hki.trans hij))).elim
    · -- Off the matching row the rectangular-diagonal hypothesis kills the entry.
      simp [hk, hdiag k i hki]

/-- A reciprocal diagonal basis vector already lies in the
orthogonal complement of the kernel of `D.toEuclideanLin`. -/
private lemma single_mem_ker_orthogonal_of_isRectangularDiagonal_nonzero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) (hD : D j i ≠ 0) (c : ℂ) :
    EuclideanSpace.single i c ∈ (D.toEuclideanLin).kerᗮ := by
  -- It suffices to show every kernel vector has zero `i`th coordinate.
  rw [Submodule.mem_orthogonal']
  intro x hx
  have hx0 : D.toEuclideanLin x = 0 := by
    simpa [LinearMap.mem_ker] using hx
  have hxj : (D.toEuclideanLin x) j = 0 := by
    simpa using congrArg (fun y => y j) hx0
  have hsum : ∑ l, D j l * x.ofLp l = D j i * x.ofLp i := by
    -- Row `j` only sees the matching column `i`.
    refine Finset.sum_eq_single i ?_ ?_
    · intro l _ hli
      have hjl : j.1 ≠ l.1 := by
        intro hEq
        apply hli
        exact Fin.ext (hEq.symm.trans hij.symm)
      simp [hdiag j l hjl]
    · intro hi
      simp at hi
  have hcoord : x i = 0 := by
    have hxj' : ∑ l, D j l * x.ofLp l = 0 := by
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hxj
    rw [hsum] at hxj'
    exact (mul_eq_zero.mp hxj').resolve_left hD
  -- Once the `i`th coordinate is zero, the inner product with the basis vector vanishes.
  simp [EuclideanSpace.inner_single_left, hcoord]

/-- The least-norm preimage of the projected basis vector is
either zero or the reciprocal matching basis vector. -/
private lemma projected_single_preimage_of_isRectangularDiagonal {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) :
    ((((kerComplementEquivRange D.toEuclideanLin
        (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
        (D.toEuclideanLin.range.orthogonalProjectionOnto
          (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
        EuclideanSpace ℂ (Fin n))) =
      if D j i = 0 then 0 else EuclideanSpace.single i ((D j i)⁻¹ : ℂ) := by
  by_cases hD : D j i = 0
  · have hproj :
        D.toEuclideanLin.range.orthogonalProjectionOnto (EuclideanSpace.single j (1 : ℂ)) = 0 :=
      rangeProjection_single_eq_zero_of_diagonal_zero D hdiag hij hD
    -- In the zero branch, the range projection vanishes, so the least-norm preimage is `0`.
    simp only [ite_eq_left hD, hproj, map_zero, Submodule.coe_zero]
  · have hproj :
        D.toEuclideanLin.range.orthogonalProjectionOnto (EuclideanSpace.single j (1 : ℂ)) =
          ⟨EuclideanSpace.single j (1 : ℂ),
            single_mem_range_of_isRectangularDiagonal_nonzero D hdiag hij hD⟩ :=
      orthogonalProjectionOnto_single_of_isRectangularDiagonal_nonzero D hdiag hij hD
    have hx :
        EuclideanSpace.single i ((D j i)⁻¹ : ℂ) ∈ (D.toEuclideanLin).kerᗮ :=
      single_mem_ker_orthogonal_of_isRectangularDiagonal_nonzero D hdiag hij hD _
    have himage :
        D.toEuclideanLin (EuclideanSpace.single i ((D j i)⁻¹ : ℂ)) =
          EuclideanSpace.single j (1 : ℂ) :=
      toEuclideanLin_single_inv_of_isRectangularDiagonal_nonzero D hdiag hij hD
    -- In the nonzero branch, the explicit reciprocal basis vector has the right image and norm.
    have hsymm :
        ((kerComplementEquivRange D.toEuclideanLin
            (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
            ⟨EuclideanSpace.single j (1 : ℂ),
              single_mem_range_of_isRectangularDiagonal_nonzero D hdiag hij hD⟩ :
            (D.toEuclideanLin).kerᗮ) =
          ⟨EuclideanSpace.single i ((D j i)⁻¹ : ℂ), hx⟩ := by
      exact kerComplementEquivRange_symm_eq_of_apply
        (T := D.toEuclideanLin) (hK := D.toEuclideanLin.ker.isCompl_orthogonal.symm)
        (y := ⟨EuclideanSpace.single j (1 : ℂ),
          single_mem_range_of_isRectangularDiagonal_nonzero D hdiag hij hD⟩)
        (x := EuclideanSpace.single i ((D j i)⁻¹ : ℂ)) hx himage
    simpa [hD, hproj] using congrArg Subtype.val hsymm

open Classical in
/-- A pseudoinverse entry is the coordinate of the least-norm preimage of the projected
codomain basis vector. -/
theorem pseudoinverse_apply_eq_projected_preimage {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (i : n) (j : m) :
    A⁺ i j =
      ((((kerComplementEquivRange A.toEuclideanLin
          (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
          (A.toEuclideanLin.range.orthogonalProjectionOnto
            (EuclideanSpace.single j (1 : ℂ))) : (A.toEuclideanLin).kerᗮ) :
          EuclideanSpace ℂ n) i) := rfl

/-- The `i`th coordinate of the least-norm preimage gives the reciprocal of the matching
nonzero diagonal entry and is zero otherwise. -/
private lemma projected_single_preimage_coord_of_isRectangularDiagonal {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    (i : Fin n) (j : Fin m) :
    ((((kerComplementEquivRange D.toEuclideanLin
        (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
        (D.toEuclideanLin.range.orthogonalProjectionOnto
          (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
        EuclideanSpace ℂ (Fin n)) i) =
      if i.1 = j.1 then if D j i = 0 then 0 else (D j i)⁻¹ else 0 := by
  by_cases hij : i.1 = j.1
  · -- On the matching diagonal, read off the coordinate from the whole-vector preimage formula.
    have hcoord :
        ((((kerComplementEquivRange D.toEuclideanLin
            (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
            (D.toEuclideanLin.range.orthogonalProjectionOnto
              (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
            EuclideanSpace ℂ (Fin n)) i) =
          (if D j i = 0 then 0 else EuclideanSpace.single i ((D j i)⁻¹ : ℂ)) i := by
      exact congrArg (fun x : EuclideanSpace ℂ (Fin n) => x i)
        (projected_single_preimage_of_isRectangularDiagonal D hdiag hij)
    have hvalue :
        (if D j i = 0 then 0 else EuclideanSpace.single i ((D j i)⁻¹ : ℂ)) i =
          if D j i = 0 then 0 else (D j i)⁻¹ := by
      by_cases hD : D j i = 0
      · simp [hD]
      · simp [hD]
    calc
      ((((kerComplementEquivRange D.toEuclideanLin
          (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
          (D.toEuclideanLin.range.orthogonalProjectionOnto
            (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
          EuclideanSpace ℂ (Fin n)) i) =
          (if D j i = 0 then 0 else EuclideanSpace.single i ((D j i)⁻¹ : ℂ)) i :=
        hcoord
      _ = if D j i = 0 then 0 else (D j i)⁻¹ := hvalue
      _ = if i.1 = j.1 then if D j i = 0 then 0 else (D j i)⁻¹ else 0 := by
        simp [hij]
  · by_cases hmatch : ∃ i0 : Fin n, i0.1 = j.1
    · rcases hmatch with ⟨i0, hi0j⟩
      have hi_ne : i ≠ i0 := by
        intro hii0
        apply hij
        simpa [hii0] using hi0j
      -- A matching column exists, but it is different from `i`, so the `i`th coordinate vanishes.
      have hcoord :
          ((((kerComplementEquivRange D.toEuclideanLin
              (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
              (D.toEuclideanLin.range.orthogonalProjectionOnto
                (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
              EuclideanSpace ℂ (Fin n)) i) =
            (if D j i0 = 0 then 0 else EuclideanSpace.single i0 ((D j i0)⁻¹ : ℂ)) i := by
        exact congrArg (fun x : EuclideanSpace ℂ (Fin n) => x i)
          (projected_single_preimage_of_isRectangularDiagonal D hdiag hi0j)
      have hvalue :
          (if D j i0 = 0 then 0 else EuclideanSpace.single i0 ((D j i0)⁻¹ : ℂ)) i = 0 := by
        by_cases hD : D j i0 = 0
        · simp [hD]
        · simp [hD, hi_ne]
      calc
        ((((kerComplementEquivRange D.toEuclideanLin
            (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
            (D.toEuclideanLin.range.orthogonalProjectionOnto
              (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
            EuclideanSpace ℂ (Fin n)) i) =
            (if D j i0 = 0 then 0 else EuclideanSpace.single i0 ((D j i0)⁻¹ : ℂ)) i :=
          hcoord
        _ = 0 := hvalue
        _ = if i.1 = j.1 then if D j i = 0 then 0 else (D j i)⁻¹ else 0 := by
          simp [hij]
    · -- If no matching column exists at all, both the range projection and its least-norm preimage
      -- are zero, so every coordinate vanishes.
      have hproj :
          D.toEuclideanLin.range.orthogonalProjectionOnto
              (EuclideanSpace.single j (1 : ℂ)) = 0 :=
        rangeProjection_single_eq_zero_of_unmatched_row
          D hdiag hmatch
      have hpreimage :
          ((((kerComplementEquivRange D.toEuclideanLin
              (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
              (D.toEuclideanLin.range.orthogonalProjectionOnto
                (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
              EuclideanSpace ℂ (Fin n))) = 0 := by
        simp only [hproj, map_zero, Submodule.coe_zero]
      simpa [hij] using congrArg (fun x : EuclideanSpace ℂ (Fin n) => x i) hpreimage

/-- For a rectangular diagonal matrix `D`, its pseudoinverse is the transpose of `D` with
each nonzero diagonal entry replaced by its reciprocal. -/
theorem pseudoinverse_apply_of_isRectangularDiagonal {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D) (i : Fin n) (j : Fin m) :
    D⁺ i j = if i.1 = j.1 then if D j i = 0 then 0 else (D j i)⁻¹ else 0 := by
  calc
    D⁺ i j =
        ((((kerComplementEquivRange D.toEuclideanLin
            (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
            (D.toEuclideanLin.range.orthogonalProjectionOnto
              (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
            EuclideanSpace ℂ (Fin n)) i) :=
      by
        have h := pseudoinverse_apply_eq_projected_preimage D i j
        rw [single_eq_of_decidableEq (Classical.decEq (Fin m)) (instDecidableEqFin m) j
          (1 : ℂ)] at h
        exact h
    _ = if i.1 = j.1 then if D j i = 0 then 0 else (D j i)⁻¹ else 0 :=
      projected_single_preimage_coord_of_isRectangularDiagonal D hdiag i j

open Classical in
/-- The action of `A⁺` gives the least-norm preimage of the range projection of any
Euclidean vector. -/
theorem pseudoinverseMulVec_eq_projected_preimage {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m) :
    pseudoinverseMulVec A b =
      ((((kerComplementEquivRange A.toEuclideanLin
          (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
          (A.toEuclideanLin.range.orthogonalProjectionOnto b) :
          (A.toEuclideanLin).kerᗮ) : EuclideanSpace ℂ n)) := by
  let F : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ n := (A⁺).toEuclideanLin
  let G : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ n :=
    ((A.toEuclideanLin).kerᗮ).subtype ∘ₗ
      ((kerComplementEquivRange A.toEuclideanLin
        (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm.toLinearMap ∘ₗ
        A.toEuclideanLin.range.orthogonalProjectionOnto.toLinearMap)
  have hsingle :
      ∀ j : m, F (EuclideanSpace.single j (1 : ℂ)) = G (EuclideanSpace.single j (1 : ℂ)) := by
    intro j
    ext i
    -- Compare both linear maps on the standard basis vectors, where the owner was defined.
    calc
      F (EuclideanSpace.single j (1 : ℂ)) i = A⁺ i j := by
        simp [F, Matrix.toLpLin_apply, PiLp.ofLp_single, Matrix.mulVec_single,
          PiLp.toLp_apply]
      _ =
          ((((kerComplementEquivRange A.toEuclideanLin
              (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
              (A.toEuclideanLin.range.orthogonalProjectionOnto
                (EuclideanSpace.single j (1 : ℂ))) : (A.toEuclideanLin).kerᗮ) :
              EuclideanSpace ℂ n) i) :=
        pseudoinverse_apply_eq_projected_preimage A i j
      _ = G (EuclideanSpace.single j (1 : ℂ)) i := by
        simp [G]
  -- Since both maps agree on the standard basis, they agree everywhere.
  have hFG : F = G :=
    (EuclideanSpace.basisFun m ℂ).toBasis.ext fun j ↦ by
      simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using hsingle j
  calc
    pseudoinverseMulVec A b = F b := rfl
    _ = G b := congrArg (fun L : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ n ↦ L b) hFG
    _ =
        ((((kerComplementEquivRange A.toEuclideanLin
            (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
            (A.toEuclideanLin.range.orthogonalProjectionOnto b) :
            (A.toEuclideanLin).kerᗮ) : EuclideanSpace ℂ n)) := by
      simp [G]

open Classical in
/-- The canonical pseudoinverse image lies in the orthogonal
complement of the kernel. -/
theorem pseudoinverseMulVec_mem_orthogonal_kernel {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m) :
    pseudoinverseMulVec A b ∈ (A.toEuclideanLin).kerᗮ := by
  -- Rewrite the owner to the chosen kernel-complement element.
  rw [pseudoinverseMulVec_eq_projected_preimage]
  exact ((kerComplementEquivRange A.toEuclideanLin
    (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
    (A.toEuclideanLin.range.orthogonalProjectionOnto b)).property

open Classical in
/-- Applying `A` to the canonical pseudoinverse image returns
the orthogonal projection onto the range of `A.toEuclideanLin`. -/
theorem toEuclideanLin_pseudoinverseMulVec_eq_range_projection {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m) :
    A.toEuclideanLin (pseudoinverseMulVec A b) =
      A.toEuclideanLin.range.orthogonalProjectionOnto b := by
  -- Rewrite to the explicit kernel-complement preimage and apply the forward equivalence.
  rw [pseudoinverseMulVec_eq_projected_preimage]
  exact congrArg Subtype.val
    ((kerComplementEquivRange A.toEuclideanLin
      (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).apply_symm_apply
      (A.toEuclideanLin.range.orthogonalProjectionOnto b))

/-- Left multiplication by a unitary factor pulls the target
vector back by the conjugate transpose before taking the canonical least-norm preimage. -/
theorem pseudoinverseMulVec_mul_unitary_left {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℂ) (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : U ∈ unitaryGroup (Fin m) ℂ) (b : EuclideanSpace ℂ (Fin m)) :
    pseudoinverseMulVec (U * B) b =
      pseudoinverseMulVec B ((Uᴴ).toEuclideanLin b) := by
  let p : B.toEuclideanLin.range := B.toEuclideanLin.range.orthogonalProjectionOnto
    ((Uᴴ).toEuclideanLin b)
  have himage :
      B.toEuclideanLin (pseudoinverseMulVec B ((Uᴴ).toEuclideanLin b)) = p := by
    have h := toEuclideanLin_pseudoinverseMulVec_eq_range_projection B ((Uᴴ).toEuclideanLin b)
    simp only [Matrix.toLpLin_apply] at h ⊢
    exact h
  have hUB :
      (U * B).toEuclideanLin = U.toEuclideanLin ∘ₗ B.toEuclideanLin := by
    -- Rewrite left multiplication as composition on Euclidean coordinate maps.
    exact Matrix.toLpLin_mul_same (p := 2) U B
  have hUleft_apply (x : EuclideanSpace ℂ (Fin m)) :
      (Uᴴ).toEuclideanLin (U.toEuclideanLin x) = x :=
    conjTranspose_toEuclideanLin_apply_of_mem_unitaryGroup U (by
      let P (d : DecidableEq (Fin m)) := U ∈ @unitaryGroup (Fin m) d _ ℂ _ _
      exact Eq.mp (congrArg P (Subsingleton.elim (inferInstance : DecidableEq (Fin m))
        (Classical.decEq (Fin m)))) hU) x
  have hx :
      pseudoinverseMulVec B ((Uᴴ).toEuclideanLin b) ∈ ((U * B).toEuclideanLin).kerᗮ := by
    -- The least-norm preimage for `B` is still orthogonal to the transported kernel.
    rw [Submodule.mem_orthogonal']
    intro z hz
    have hz0 : (U * B).toEuclideanLin z = 0 := by
      simpa [LinearMap.mem_ker] using hz
    have hzB0 : B.toEuclideanLin z = 0 := by
      have hUz0 : (Uᴴ).toEuclideanLin ((U * B).toEuclideanLin z) = 0 := by
        simpa using congrArg ((Uᴴ).toEuclideanLin) hz0
      simpa [hUB, LinearMap.comp_apply, hUleft_apply] using hUz0
    have hzB : z ∈ B.toEuclideanLin.ker := by
      simpa [LinearMap.mem_ker] using hzB0
    exact (Submodule.mem_orthogonal' _ _).1
      (pseudoinverseMulVec_mem_orthogonal_kernel B ((Uᴴ).toEuclideanLin b)) z hzB
  have hy_mem : U.toEuclideanLin p ∈ ((U * B).toEuclideanLin).range := by
    -- The transported projected image is visibly in the range of `U * B`.
    refine ⟨pseudoinverseMulVec B ((Uᴴ).toEuclideanLin b), ?_⟩
    calc
      (U * B).toEuclideanLin (pseudoinverseMulVec B ((Uᴴ).toEuclideanLin b)) =
          U.toEuclideanLin
            (B.toEuclideanLin (pseudoinverseMulVec B ((Uᴴ).toEuclideanLin b))) := by
        simp [hUB, LinearMap.comp_apply]
      _ = U.toEuclideanLin p := by
        rw [himage]
  have horth : b - U.toEuclideanLin p ∈ ((U * B).toEuclideanLin).rangeᗮ := by
    -- The residual is orthogonal after pulling it back through the unitary action.
    rw [Submodule.mem_orthogonal']
    intro z hz
    rcases hz with ⟨w, rfl⟩
    have hbase :
        inner ℂ (((Uᴴ).toEuclideanLin b) - p) (B.toEuclideanLin w) = 0 := by
      exact (Submodule.mem_orthogonal' _ _).1
        (Submodule.sub_starProjection_mem_orthogonal
          (K := B.toEuclideanLin.range) ((Uᴴ).toEuclideanLin b))
        (B.toEuclideanLin w) ⟨w, rfl⟩
    calc
      inner ℂ (b - U.toEuclideanLin p) ((U * B).toEuclideanLin w) =
          inner ℂ (b - U.toEuclideanLin p) (U.toEuclideanLin (B.toEuclideanLin w)) := by
        simp [hUB, LinearMap.comp_apply]
      _ = inner ℂ ((Uᴴ).toEuclideanLin (b - U.toEuclideanLin p)) (B.toEuclideanLin w) := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        exact (LinearMap.adjoint_inner_left (A := U.toEuclideanLin)
            (x := B.toEuclideanLin w) (y := b - U.toEuclideanLin p)).symm
      _ = inner ℂ (((Uᴴ).toEuclideanLin b) - p) (B.toEuclideanLin w) := by
        simp [LinearMap.map_sub, hUleft_apply]
      _ = 0 := hbase
  have hproj :
      ((U * B).toEuclideanLin).range.orthogonalProjectionOnto b = ⟨U.toEuclideanLin p, hy_mem⟩ := by
    -- The transported image is exactly the orthogonal projection onto the new range.
    apply Subtype.ext
    exact Submodule.eq_starProjection_of_mem_orthogonal hy_mem horth
  have hsymm :
      ((kerComplementEquivRange (U * B).toEuclideanLin
          (((U * B).toEuclideanLin).ker.isCompl_orthogonal.symm)).symm
          (((U * B).toEuclideanLin).range.orthogonalProjectionOnto b) :
          ((U * B).toEuclideanLin).kerᗮ) =
        ⟨pseudoinverseMulVec B ((Uᴴ).toEuclideanLin b), hx⟩ := by
    -- Uniqueness in the kernel complement identifies the transported candidate.
    refine kerComplementEquivRange_symm_eq_of_apply
      (T := (U * B).toEuclideanLin)
      (hK := ((U * B).toEuclideanLin).ker.isCompl_orthogonal.symm)
      (y := ((U * B).toEuclideanLin).range.orthogonalProjectionOnto b)
      (x := pseudoinverseMulVec B ((Uᴴ).toEuclideanLin b))
      hx ?_
    calc
      (U * B).toEuclideanLin (pseudoinverseMulVec B ((Uᴴ).toEuclideanLin b)) = U.toEuclideanLin p := by
        rw [hUB, LinearMap.comp_apply, himage]
      _ = (((U * B).toEuclideanLin).range.orthogonalProjectionOnto b : EuclideanSpace ℂ (Fin m)) := by
        symm
        exact congrArg Subtype.val hproj
  -- Rewrite the owner definition to the chosen kernel-complement preimage.
  rw [pseudoinverseMulVec_eq_projected_preimage]
  exact congrArg Subtype.val hsymm

/-- Right multiplication by a unitary factor transports the
canonical least-norm preimage through the corresponding Euclidean action. -/
theorem pseudoinverseMulVec_mul_unitary_right {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ unitaryGroup (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m)) :
    pseudoinverseMulVec (B * Vᴴ) b =
      V.toEuclideanLin (pseudoinverseMulVec B b) := by
  let x0 := pseudoinverseMulVec B b
  have himage : B.toEuclideanLin x0 = B.toEuclideanLin.range.orthogonalProjectionOnto b := by
    have h := toEuclideanLin_pseudoinverseMulVec_eq_range_projection B b
    simp only [Matrix.toLpLin_apply] at h ⊢
    exact h
  have hBV :
      (B * Vᴴ).toEuclideanLin = B.toEuclideanLin ∘ₗ (Vᴴ).toEuclideanLin := by
    -- Rewrite right multiplication as composition on Euclidean coordinate maps.
    exact Matrix.toLpLin_mul_same (p := 2) B Vᴴ
  have hVleft_apply (x : EuclideanSpace ℂ (Fin n)) :
      (Vᴴ).toEuclideanLin (V.toEuclideanLin x) = x :=
    conjTranspose_toEuclideanLin_apply_of_mem_unitaryGroup V (by
      let P (d : DecidableEq (Fin n)) := V ∈ @unitaryGroup (Fin n) d _ ℂ _ _
      exact Eq.mp (congrArg P (Subsingleton.elim (inferInstance : DecidableEq (Fin n))
        (Classical.decEq (Fin n)))) hV) x
  have hx : V.toEuclideanLin x0 ∈ ((B * Vᴴ).toEuclideanLin).kerᗮ := by
    -- Rotating a least-norm preimage by `V` preserves orthogonality to the transported kernel.
    rw [Submodule.mem_orthogonal']
    intro z hz
    have hz0 : (B * Vᴴ).toEuclideanLin z = 0 := by
      simpa [LinearMap.mem_ker] using hz
    have hzB0 : B.toEuclideanLin ((Vᴴ).toEuclideanLin z) = 0 := by
      simpa [hBV, LinearMap.comp_apply] using hz0
    have hzB : (Vᴴ).toEuclideanLin z ∈ B.toEuclideanLin.ker := by
      simpa [LinearMap.mem_ker] using hzB0
    calc
      inner ℂ (V.toEuclideanLin x0) z = inner ℂ x0 ((Vᴴ).toEuclideanLin z) := by
        simpa [Matrix.toEuclideanLin_conjTranspose_eq_adjoint] using
          (LinearMap.adjoint_inner_right (A := V.toEuclideanLin)
            (x := x0) (y := z)).symm
      _ = 0 := by
        exact (Submodule.mem_orthogonal' _ _).1
          (pseudoinverseMulVec_mem_orthogonal_kernel B b) ((Vᴴ).toEuclideanLin z) hzB
  have hy_mem : B.toEuclideanLin x0 ∈ ((B * Vᴴ).toEuclideanLin).range := by
    -- The projected image for `B` is still in the range after inserting `Vᴴ`.
    refine ⟨V.toEuclideanLin x0, ?_⟩
    calc
      (B * Vᴴ).toEuclideanLin (V.toEuclideanLin x0) =
          B.toEuclideanLin ((Vᴴ).toEuclideanLin (V.toEuclideanLin x0)) := by
        simp [hBV, LinearMap.comp_apply]
      _ = B.toEuclideanLin x0 := by
        rw [hVleft_apply]
  have horth : b - B.toEuclideanLin x0 ∈ ((B * Vᴴ).toEuclideanLin).rangeᗮ := by
    -- Every vector in the new range already lies in the old range, so the same residual is orthogonal.
    rw [Submodule.mem_orthogonal']
    intro z hz
    rcases hz with ⟨w, rfl⟩
    have hzB : (B * Vᴴ).toEuclideanLin w ∈ B.toEuclideanLin.range := by
      refine ⟨(Vᴴ).toEuclideanLin w, ?_⟩
      simp [hBV, LinearMap.comp_apply]
    calc
      inner ℂ (b - B.toEuclideanLin x0) ((B * Vᴴ).toEuclideanLin w) =
          inner ℂ (b - B.toEuclideanLin.range.orthogonalProjectionOnto b)
            ((B * Vᴴ).toEuclideanLin w) := by
        rw [himage]
      _ = 0 := by
        exact (Submodule.mem_orthogonal' _ _).1
          (Submodule.sub_starProjection_mem_orthogonal (K := B.toEuclideanLin.range) b)
          ((B * Vᴴ).toEuclideanLin w) hzB
  have hproj :
      ((B * Vᴴ).toEuclideanLin).range.orthogonalProjectionOnto b = ⟨B.toEuclideanLin x0, hy_mem⟩ := by
    -- The image of the rotated least-norm preimage is the orthogonal projection onto the new range.
    apply Subtype.ext
    exact Submodule.eq_starProjection_of_mem_orthogonal hy_mem horth
  have hsymm :
      ((kerComplementEquivRange (B * Vᴴ).toEuclideanLin
          (((B * Vᴴ).toEuclideanLin).ker.isCompl_orthogonal.symm)).symm
          (((B * Vᴴ).toEuclideanLin).range.orthogonalProjectionOnto b) :
          ((B * Vᴴ).toEuclideanLin).kerᗮ) =
        ⟨V.toEuclideanLin x0, hx⟩ := by
    -- Uniqueness in the kernel complement identifies the rotated candidate.
    refine kerComplementEquivRange_symm_eq_of_apply
      (T := (B * Vᴴ).toEuclideanLin)
      (hK := ((B * Vᴴ).toEuclideanLin).ker.isCompl_orthogonal.symm)
      (y := ((B * Vᴴ).toEuclideanLin).range.orthogonalProjectionOnto b)
      (x := V.toEuclideanLin x0)
      hx ?_
    calc
      (B * Vᴴ).toEuclideanLin (V.toEuclideanLin x0) = B.toEuclideanLin x0 := by
        rw [hBV, LinearMap.comp_apply, hVleft_apply]
      _ = (((B * Vᴴ).toEuclideanLin).range.orthogonalProjectionOnto b : EuclideanSpace ℂ (Fin m)) := by
        symm
        exact congrArg Subtype.val hproj
  -- Rewrite the owner definition to the chosen rotated preimage.
  rw [pseudoinverseMulVec_eq_projected_preimage]
  exact congrArg Subtype.val hsymm

/-- For a singular value decomposition `A = U * D * Vᴴ`, the pseudoinverse is
`A⁺ = V * D⁺ * Uᴴ`. -/
theorem pseudoinverse_eq_mul_pseudoinverse_of_singularValueDecomposition {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (U : Matrix (Fin m) (Fin m) ℂ)
    (D : Matrix (Fin m) (Fin n) ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hSVD : IsSingularValueDecomposition A U D V) :
    A⁺ = V * D⁺ * Uᴴ := by
  rcases hSVD with ⟨hA, hU, hV, -, -⟩
  apply Matrix.ext
  intro i j
  let e : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single j (1 : ℂ)
  have hvec : (A⁺).toEuclideanLin e = (V * D⁺ * Uᴴ).toEuclideanLin e := by
    calc
      (A⁺).toEuclideanLin e = pseudoinverseMulVec ((U * D) * Vᴴ) e := by
        rw [← hA]
        exact (pseudoinverseMulVec_eq_toEuclideanLin_pseudoinverse A e).symm
      _ = V.toEuclideanLin (pseudoinverseMulVec (U * D) e) :=
        pseudoinverseMulVec_mul_unitary_right (U * D) V hV e
      _ = V.toEuclideanLin (pseudoinverseMulVec D ((Uᴴ).toEuclideanLin e)) := by
        rw [pseudoinverseMulVec_mul_unitary_left D U hU e]
      _ = (V * D⁺ * Uᴴ).toEuclideanLin e := by
        change V.toEuclideanLin ((D⁺).toEuclideanLin ((Uᴴ).toEuclideanLin e)) = _
        rw [Matrix.mul_assoc]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  simpa only [e, Matrix.toLpLin_apply, PiLp.ofLp_single, Matrix.mulVec_single_one,
    PiLp.toLp_apply, Matrix.col_apply]
    using congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ x i) hvec

end Matrix
