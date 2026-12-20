/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.LinearAlgebra.Matrix.Basis
import ReasLib.LinearAlgebra.Basis.SmithNormalForm
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Smith.Existence
import ReasLib.LinearAlgebra.Matrix.ColumnPadding
import ReasLib.LinearAlgebra.Matrix.SmithNormalForm.Rectangular

/-!
# Smith normal form for matrices over a principal ideal domain

Smith bases for the range inclusion and a splitting of the range restriction
give invertible left and right matrix factors. These factors also yield a
descent step by moving the first ordered pivot to the head.
-/

universe u v w

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

section ChangeOfBasis

variable {R : Type u} [CommRing R]

/-- The reverse change-of-basis matrix is a two-sided inverse of the
forward change-of-basis matrix. -/
lemma gaussInvertibleMatrix_basis_toMatrix
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {M : Type v} [AddCommGroup M] [Module R M]
    (b b' : Module.Basis ι R M) :
    GaussInvertibleMatrix (b.toMatrix b') := by
  exact ⟨b'.toMatrix b, Module.Basis.toMatrix_mul_toMatrix_flip b' b,
    Module.Basis.toMatrix_mul_toMatrix_flip b b'⟩

/-- The matrix of `A` in new coordinate bases is obtained by multiplying
`A` on the left and right by the corresponding change-of-basis matrices. -/
theorem basis_change_toMatrix_eq_mul_standard
    {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (bm' : Module.Basis m R (m → R)) (bn' : Module.Basis n R (n → R))
    (A : Matrix m n R) :
    LinearMap.toMatrix bn' bm' (Matrix.toLin' A) =
      bm'.toMatrix (Pi.basisFun R m) * A * (Pi.basisFun R n).toMatrix bn' := by
  classical
  have h :=
    (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      bn' (Pi.basisFun R n) bm' (Pi.basisFun R m) (Matrix.toLin' A)).symm
  rw [h]
  rw [← Matrix.toLin_eq_toLin']
  rw [LinearMap.toMatrix_toLin]

end ChangeOfBasis

section RangeFactorization

variable {R : Type u} [CommRing R]

/-- A linear map factors through the inclusion of its range. -/
private theorem linearMap_eq_range_subtype_comp_rangeRestrict
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    f = (LinearMap.range f).subtype.comp f.rangeRestrict :=
  rfl

/--
Matrix form of the range factorization `f = range(f).subtype ∘ f.rangeRestrict`.

The left factor is an inclusion matrix for the range submodule; the right
factor is the matrix of the surjection onto that range.
-/
theorem linearMap_toMatrix_eq_range_subtype_mul_rangeRestrict
    {m n r : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (bm : Module.Basis m R M) (bn : Module.Basis n R N)
    (f : M →ₗ[R] N)
    (br : Module.Basis r R (LinearMap.range f)) :
    LinearMap.toMatrix bm bn f =
      LinearMap.toMatrix br bn (LinearMap.range f).subtype *
        LinearMap.toMatrix bm br f.rangeRestrict := by
  classical
  have h :=
    LinearMap.toMatrix_comp bm br bn (LinearMap.range f).subtype f.rangeRestrict
  simpa [← linearMap_eq_range_subtype_comp_rangeRestrict f] using h

/--
Standard-basis matrix form of the range factorization of a concrete matrix.
-/
theorem matrix_eq_range_subtype_mul_rangeRestrict
    {m n r : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (A : Matrix m n R)
    (br : Module.Basis r R (LinearMap.range (Matrix.toLin' A))) :
    A =
      LinearMap.toMatrix br (Pi.basisFun R m) (LinearMap.range (Matrix.toLin' A)).subtype *
        LinearMap.toMatrix (Pi.basisFun R n) br (Matrix.toLin' A).rangeRestrict := by
  classical
  have h :=
    linearMap_toMatrix_eq_range_subtype_mul_rangeRestrict
      (R := R) (bm := Pi.basisFun R n) (bn := Pi.basisFun R m)
      (f := Matrix.toLin' A) (br := br)
  have hstd :
      LinearMap.toMatrix (Pi.basisFun R n) (Pi.basisFun R m) (Matrix.toLin' A) = A := by
    rw [← Matrix.toLin_eq_toLin']
    exact LinearMap.toMatrix_toLin (Pi.basisFun R n) (Pi.basisFun R m) A
  rwa [hstd] at h

/--
Writing a concrete matrix map in a reindexed standard column basis reindexes the
columns of the original matrix.
-/
theorem toMatrix_reindex_standard_domain_eq_reindex
    {m n n' : Type u} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (A : Matrix m n R) (e : n ≃ n') :
    LinearMap.toMatrix ((Pi.basisFun R n).reindex e) (Pi.basisFun R m)
        (Matrix.toLin' A) =
      Matrix.reindex (Equiv.refl m) e A := by
  classical
  ext i j
  rw [LinearMap.toMatrix_apply]
  rw [Matrix.toLin'_apply]
  rw [Module.Basis.reindex_apply]
  rw [Pi.basisFun_repr]
  rw [Matrix.reindex_apply]
  rw [Pi.basisFun_apply]
  rw [Matrix.mulVec_single_one]
  rfl

end RangeFactorization

section SubmoduleMatrix

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {N : Submodule R M} {rank : ℕ}

/-- Lift finite Smith-rank indices into the same universe as the ambient basis index. -/
abbrev PIDSmithRankIdx (rank : ℕ) : Type u :=
  ULift.{u, 0} (Fin rank)

/-- The canonical equivalence from `Fin rank` to its universe lift. -/
def pidSmithRankEquiv (rank : ℕ) : Fin rank ≃ ULift.{u, 0} (Fin rank) :=
  Equiv.ulift.symm

/-- Smith bases for a submodule inclusion and adjacent divisibility of their
coefficients give rectangular Smith pivot data, with the column index lifted. -/
noncomputable def smithNormalFormData_of_basisSmithNormalForm
    (snf : Module.Basis.SmithNormalForm N ι rank)
    (hchain : ∀ k : Fin rank, (hnext : (k : Nat) + 1 < rank) →
      snf.a k ∣ snf.a ⟨(k : Nat) + 1, hnext⟩) :
    SmithNormalFormData (R := R) (m := ι) (n := PIDSmithRankIdx rank)
      (fun i (j : PIDSmithRankIdx rank) =>
        LinearMap.toMatrix snf.bN snf.bM N.subtype i j.down) where
  r := PIDSmithRankIdx rank
  fintype_r := inferInstance
  order :=
    (finCongr (by simp [PIDSmithRankIdx])).trans (pidSmithRankEquiv rank)
  row := fun k => snf.f k.down
  col := fun k => k
  diag := fun k => snf.a k.down
  row_injective := by
    intro a b h
    cases a
    cases b
    exact congrArg ULift.up (snf.f.injective h)
  col_injective := by
    intro a b h
    exact h
  entry_diag := by
    intro k
    rw [LinearMap.toMatrix_apply]
    have hrepr :
        (snf.bM.repr ((snf.bN k.down : N) : M)) (snf.f k.down) =
          snf.a k.down := by
      simpa using
        congrArg (fun x : M => snf.bM.repr x (snf.f k.down)) (snf.snf k.down)
    exact hrepr
  entry_zero := by
    intro i j h
    have hne : snf.f j.down ≠ i := by
      specialize h j
      simpa using h
    rw [LinearMap.toMatrix_apply]
    change (snf.bM.repr ((snf.bN j.down : N) : M)) i = 0
    rw [snf.snf j.down]
    simp [hne]
  divides_chain := by
    intro k hnext
    let e : Fin (Fintype.card (PIDSmithRankIdx rank)) ≃ Fin rank :=
      finCongr (by simp [PIDSmithRankIdx])
    have hnext' : (e k : Nat) + 1 < rank := by
      simpa [e, finCongr, PIDSmithRankIdx] using hnext
    simpa [e, finCongr, PIDSmithRankIdx, pidSmithRankEquiv] using! hchain (e k) hnext'

/--
The inclusion matrix in Smith bases, with column indices lifted to the ambient
universe, is in Smith normal form if successive coefficients satisfy divisibility.
-/
theorem isSmithNormalForm_of_basisSmithNormalForm
    (snf : Module.Basis.SmithNormalForm N ι rank)
    (hchain : ∀ k : Fin rank, (hnext : (k : Nat) + 1 < rank) →
      snf.a k ∣ snf.a ⟨(k : Nat) + 1, hnext⟩) :
    IsSmithNormalForm (R := R) (m := ι) (n := PIDSmithRankIdx rank)
      (fun i (j : PIDSmithRankIdx rank) =>
        LinearMap.toMatrix snf.bN snf.bM N.subtype i j.down) :=
  ⟨smithNormalFormData_of_basisSmithNormalForm snf hchain⟩

/--
The inclusion matrix in Smith bases is in Smith normal form when the submodule
basis is reindexed by the lifted rank indices and each coefficient divides its successor.
-/
theorem isSmithNormalForm_of_basisSmithNormalForm_reindex
    (snf : Module.Basis.SmithNormalForm N ι rank)
    (hchain : ∀ k : Fin rank, (hnext : (k : Nat) + 1 < rank) →
      snf.a k ∣ snf.a ⟨(k : Nat) + 1, hnext⟩) :
    IsSmithNormalForm
      (LinearMap.toMatrix
        (snf.bN.reindex (pidSmithRankEquiv rank)) snf.bM N.subtype) := by
  classical
  have hmat :
      LinearMap.toMatrix
          (snf.bN.reindex (pidSmithRankEquiv rank)) snf.bM N.subtype =
        (fun i (j : PIDSmithRankIdx rank) =>
          LinearMap.toMatrix snf.bN snf.bM N.subtype i j.down) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, pidSmithRankEquiv]
  rw [hmat]
  exact isSmithNormalForm_of_basisSmithNormalForm snf hchain

/-- A submodule inclusion written in any ambient basis and its Smith basis
admits invertible factors taking it to Smith normal form when successive
Smith coefficients satisfy divisibility. -/
theorem hasSmithNormalForm_subtype_matrix_of_basisSmithNormalForm
    (b : Module.Basis ι R M)
    (snf : Module.Basis.SmithNormalForm N ι rank)
    (hchain : ∀ k : Fin rank, (hnext : (k : Nat) + 1 < rank) →
      snf.a k ∣ snf.a ⟨(k : Nat) + 1, hnext⟩) :
  HasSmithNormalForm
      (LinearMap.toMatrix
        (snf.bN.reindex (pidSmithRankEquiv rank)) b N.subtype) := by
  classical
  let bN := snf.bN.reindex (pidSmithRankEquiv rank)
  let A := LinearMap.toMatrix bN b N.subtype
  let D := LinearMap.toMatrix bN snf.bM N.subtype
  refine ⟨snf.bM.toMatrix b, 1, D,
    gaussInvertibleMatrix_basis_toMatrix snf.bM b,
    gaussInvertibleMatrix_one,
    ?_, ?_⟩
  · exact isSmithNormalForm_of_basisSmithNormalForm_reindex snf hchain
  · have hchange :
        D = snf.bM.toMatrix b * A * bN.toMatrix bN := by
      exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
        bN bN snf.bM b N.subtype).symm
    simp [A, D, bN] at hchange ⊢

end SubmoduleMatrix

/-- A basis of the domain indexed by a sum, whose first block maps to the
given target basis and whose second block maps to zero. -/
structure ProjectionBasisData
    (R : Type u) [CommRing R]
    {M P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    {r k : Type u} [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k]
    (f : M →ₗ[R] P) (br : Module.Basis r R P) : Type (u + 1) where
  basis : Module.Basis (r ⊕ k) R M
  map_inl : ∀ i : r, f (basis (Sum.inl i)) = br i
  map_inr : ∀ i : k, f (basis (Sum.inr i)) = 0

/--
A projection-compatible basis writes a linear map as the explicit left
projection matrix `[I 0]`.
-/
theorem toMatrix_projectionBasisData_eq_leftProjection
    {R : Type u} [CommRing R]
    {M P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    {r k : Type u} [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k]
    (f : M →ₗ[R] P) (br : Module.Basis r R P)
    (data : ProjectionBasisData R f br) :
    LinearMap.toMatrix data.basis br f =
      Matrix.leftProjection (R := R) (n := r) (κ := k) := by
  classical
  ext i j
  cases j with
  | inl j =>
      rw [LinearMap.toMatrix_apply]
      rw [data.map_inl]
      rw [Module.Basis.repr_self_apply]
      by_cases h : i = j
      · simp [Matrix.leftProjection, h]
      · have hji : j ≠ i := fun hji => h hji.symm
        simp [Matrix.leftProjection, h, hji]
  | inr j =>
      rw [LinearMap.toMatrix_apply]
      rw [data.map_inr]
      simp [Matrix.leftProjection]

/-- A product splitting `M ≃ₗ[R] P × K` with a finite basis of `K`. The map
`f` sends the pulled-back first basis block to `br` and the second to zero. -/
structure ProjectionSplitEquivData
    (R : Type u) [CommRing R]
    {M P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    {r : Type u} [Fintype r] [DecidableEq r]
    (f : M →ₗ[R] P) (br : Module.Basis r R P) : Type (u + 1) where
  kerIdx : Type u
  fintype_kerIdx : Fintype kerIdx
  decidableEq_kerIdx : DecidableEq kerIdx
  K : Type u
  addCommGroup_K : AddCommGroup K
  module_K : @Module R K _ addCommGroup_K.toAddCommMonoid
  basis_K : @Module.Basis kerIdx R K _ addCommGroup_K.toAddCommMonoid module_K
  splitEquiv : @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) _ _
    M (P × K) _ (@Prod.instAddCommMonoid P K _ addCommGroup_K.toAddCommMonoid)
    _ (@Prod.instModule R P K _ _ addCommGroup_K.toAddCommMonoid _ module_K)
  map_inl : ∀ i : r,
    f (splitEquiv.symm
      (@LinearMap.inl R P K _ _ addCommGroup_K.toAddCommMonoid _ module_K (br i))) = br i
  map_inr : ∀ i : kerIdx,
    f (splitEquiv.symm
      (@LinearMap.inr R P K _ _ addCommGroup_K.toAddCommMonoid _ module_K (basis_K i))) = 0

/-- For a right inverse `s` of `f`, the linear map into `ker f` sends
`x` to `x - s (f x)`. -/
noncomputable def kernelComplementMapOfRightInverse
    {R : Type u} [CommRing R]
    {M P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] P) (s : P →ₗ[R] M)
    (hs : f.comp s = LinearMap.id) :
    M →ₗ[R] LinearMap.ker f where
  toFun x := by
    refine ⟨x - s (f x), ?_⟩
    have hfs : f (s (f x)) = f x := by
      have hpoint := congrArg (fun g : P →ₗ[R] P => g (f x)) hs
      simpa using hpoint
    simp [hfs]
  map_add' x y := by
    apply Subtype.ext
    change (x + y) - s (f (x + y)) = (x - s (f x)) + (y - s (f y))
    simp only [map_add]
    abel
  map_smul' a x := by
    apply Subtype.ext
    change a • x - s (f (a • x)) = a • (x - s (f x))
    simp only [map_smul, smul_sub]

/-- A right inverse `s` of `f` gives a product equivalence with forward map
`x ↦ (f x, x - s (f x))` and inverse `(p, k) ↦ s p + k`. -/
noncomputable def linearEquivProdKerOfRightInverse
    {R : Type u} [CommRing R]
    {M P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] P) (s : P →ₗ[R] M)
    (hs : f.comp s = LinearMap.id) :
    M ≃ₗ[R] P × LinearMap.ker f where
  toLinearMap := LinearMap.prod f (kernelComplementMapOfRightInverse f s hs)
  invFun y := s y.1 + y.2.1
  left_inv x := by
    simp [kernelComplementMapOfRightInverse]
  right_inv y := by
    ext
    · have hfs : f (s y.1) = y.1 := by
        have hpoint := congrArg (fun g : P →ₗ[R] P => g y.1) hs
        simpa using hpoint
      simp [hfs]
    · have hfs : f (s y.1) = y.1 := by
        have hpoint := congrArg (fun g : P →ₗ[R] P => g y.1) hs
        simpa using hpoint
      have hfy : f (s y.1 + y.2.1) = y.1 := by
        simp [map_add, hfs]
      simp [kernelComplementMapOfRightInverse, hfy, add_sub_cancel_left]

/-- The split equivalence from a right inverse has first projection `f`. -/
theorem linearEquivProdKerOfRightInverse_fst_comp
    {R : Type u} [CommRing R]
    {M P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] P) (s : P →ₗ[R] M)
    (hs : f.comp s = LinearMap.id) :
    (LinearMap.fst R P (LinearMap.ker f)).comp
        (linearEquivProdKerOfRightInverse f s hs).toLinearMap = f := by
  ext x
  rfl

/-- A product equivalence `e` with `fst ∘ e = f` yields a splitting whose
first basis block maps to the target basis and whose second block maps to zero. -/
noncomputable def projectionSplitEquivData_of_fst_comp
    {R : Type u} [CommRing R]
    {M P K : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [AddCommGroup K] [Module R K]
    {r k : Type u} [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k]
    (f : M →ₗ[R] P) (br : Module.Basis r R P)
    (bk : Module.Basis k R K)
    (e : M ≃ₗ[R] P × K)
    (he : (LinearMap.fst R P K).comp e.toLinearMap = f) :
    ProjectionSplitEquivData R f br where
  kerIdx := k
  fintype_kerIdx := inferInstance
  decidableEq_kerIdx := inferInstance
  K := K
  addCommGroup_K := inferInstance
  module_K := inferInstance
  basis_K := bk
  splitEquiv := e
  map_inl := by
    intro i
    have hpoint :=
      congrArg (fun g : M →ₗ[R] P =>
        g (e.symm (LinearMap.inl R P K (br i)))) he
    simpa using hpoint.symm
  map_inr := by
    intro i
    have hpoint :=
      congrArg (fun g : M →ₗ[R] P =>
        g (e.symm (LinearMap.inr R P K (bk i)))) he
    simpa using hpoint.symm

/-- A right inverse of `f` and a finite basis of its kernel give a product
splitting whose first projection is `f`. -/
noncomputable def projectionSplitEquivData_of_rightInverse
    {R : Type u} [CommRing R]
    {M P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    {r k : Type u} [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k]
    (f : M →ₗ[R] P) (br : Module.Basis r R P)
    (s : P →ₗ[R] M) (hs : f.comp s = LinearMap.id)
    (bk : Module.Basis k R (LinearMap.ker f)) :
    ProjectionSplitEquivData R f br :=
  projectionSplitEquivData_of_fst_comp
    (f := f) (br := br) (bk := bk)
    (linearEquivProdKerOfRightInverse f s hs)
    (linearEquivProdKerOfRightInverse_fst_comp f s hs)

/-- A surjective map `f` onto a module with a basis admits a linear section
`s` with `f.comp s = LinearMap.id`. -/
noncomputable def rightInverseOfSurjectiveOfBasis
    {R : Type u} [CommRing R]
    {M P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    {r : Type u} (f : M →ₗ[R] P) (br : Module.Basis r R P)
    (hf : LinearMap.range f = ⊤) :
    {s : P →ₗ[R] M // f.comp s = LinearMap.id} := by
  classical
  let h := @LinearMap.exists_rightInverse_of_surjective R _ P _ _ M _ _
    (Module.Projective.of_basis br) f hf
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

/--
The range restriction of any map has a linear right inverse after choosing a
basis of the range.
-/
noncomputable def rightInverseOfRangeRestrictOfBasis
    {R : Type u} [CommRing R]
    {M P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    {r : Type u}
    (f : M →ₗ[R] P) (br : Module.Basis r R (LinearMap.range f)) :
    {s : LinearMap.range f →ₗ[R] M // f.rangeRestrict.comp s = LinearMap.id} :=
  rightInverseOfSurjectiveOfBasis f.rangeRestrict br (LinearMap.range_rangeRestrict f)

/-- A surjection onto a based module splits as the product of the target and
the kernel, with the supplied finite basis on the kernel. -/
noncomputable def projectionSplitEquivData_of_kernelBasis
    {R : Type u} [CommRing R]
    {M P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    {r k : Type u} [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k]
    (f : M →ₗ[R] P) (br : Module.Basis r R P)
    (hf : LinearMap.range f = ⊤)
    (bk : Module.Basis k R (LinearMap.ker f)) :
    ProjectionSplitEquivData R f br := by
  classical
  let sec := rightInverseOfSurjectiveOfBasis f br hf
  exact projectionSplitEquivData_of_rightInverse
    (f := f) (br := br) sec.val sec.property bk

/-- A finite basis for the kernel of the range restriction of a matrix over
a principal ideal domain. -/
noncomputable def kernelBasisOfRangeRestrictPid
    {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {m n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix m n R) :
    Σ k : ℕ, Module.Basis (Fin k) R
      (LinearMap.ker (Matrix.toLin' A).rangeRestrict) :=
  Submodule.basisOfPid (Pi.basisFun R n)
    (LinearMap.ker (Matrix.toLin' A).rangeRestrict)

/-- Over a PID, a finite basis of a matrix map's range determines a product
splitting of the column module into the range and a based kernel. -/
noncomputable def projectionSplitEquivDataOfRangeRestrictPid
    {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {m n r : Type u} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (A : Matrix m n R)
    (br : Module.Basis r R (LinearMap.range (Matrix.toLin' A))) :
    ProjectionSplitEquivData R (Matrix.toLin' A).rangeRestrict br := by
  classical
  let kb := kernelBasisOfRangeRestrictPid (R := R) A
  exact projectionSplitEquivData_of_kernelBasis
    (R := R)
    (M := n → R)
    (P := LinearMap.range (Matrix.toLin' A))
    (r := r)
    (k := PIDSmithRankIdx kb.1)
    (f := (Matrix.toLin' A).rangeRestrict)
    (br := br)
    (hf := LinearMap.range_rangeRestrict (Matrix.toLin' A))
    (bk := kb.2.reindex (pidSmithRankEquiv kb.1))

private noncomputable def indexEquivOfProdBasis
    {R : Type u} [CommRing R] [InvariantBasisNumber R]
    {M P K : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [AddCommGroup K] [Module R K]
    {n r k : Type u}
    (bn : Module.Basis n R M) (br : Module.Basis r R P)
    (bk : Module.Basis k R K) (e : M ≃ₗ[R] P × K) :
    n ≃ r ⊕ k :=
  bn.indexEquiv ((br.prod bk).map e.symm)

/-- Comparing a domain basis with the pulled-back product basis identifies
its index type with the sum of the target and kernel basis index types. -/
noncomputable def indexEquivOfProjectionSplitEquivData
    {R : Type u} [CommRing R] [InvariantBasisNumber R]
    {M P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    {n r : Type u} [Fintype r] [DecidableEq r]
    (bn : Module.Basis n R M) (br : Module.Basis r R P)
    {f : M →ₗ[R] P}
    (data : ProjectionSplitEquivData R f br) :
    n ≃ r ⊕ data.kerIdx :=
  @indexEquivOfProdBasis R _ _ M P data.K _ _ _ _ data.addCommGroup_K data.module_K
    n r data.kerIdx bn br data.basis_K data.splitEquiv

/-- A product splitting of a matrix's range restriction identifies its
original columns with the sum of the range and kernel basis indices. -/
noncomputable def colEquivOfProjectionSplitEquivData
    {R : Type u} [CommRing R] [InvariantBasisNumber R]
    {m n r : Type u} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix m n R)
    (br : Module.Basis r R (LinearMap.range (Matrix.toLin' A)))
    (data : ProjectionSplitEquivData R (Matrix.toLin' A).rangeRestrict br) :
    n ≃ r ⊕ data.kerIdx :=
  indexEquivOfProjectionSplitEquivData
    (R := R) (M := n → R) (P := LinearMap.range (Matrix.toLin' A))
    (bn := Pi.basisFun R n) (br := br) data

private noncomputable def projectionBasisData_of_prod
    {R : Type u} [CommRing R]
    {M P K : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [AddCommGroup K] [Module R K]
    {r k : Type u} [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k]
    (f : M →ₗ[R] P) (br : Module.Basis r R P) (bk : Module.Basis k R K)
    (e : M ≃ₗ[R] P × K)
    (hinl : ∀ i, f (e.symm (LinearMap.inl R P K (br i))) = br i)
    (hinr : ∀ i, f (e.symm (LinearMap.inr R P K (bk i))) = 0) :
    ProjectionBasisData (k := k) R f br where
  basis := (br.prod bk).map e.symm
  map_inl := by
    intro i
    rw [Module.Basis.map_apply, Module.Basis.prod_apply]
    exact hinl i
  map_inr := by
    intro i
    rw [Module.Basis.map_apply, Module.Basis.prod_apply]
    exact hinr i

/-- A split-product equivalence supplies a projection-compatible basis. -/
noncomputable def projectionBasisData_of_splitEquivData
    {R : Type u} [CommRing R]
    {M P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    {r : Type u} [Fintype r] [DecidableEq r]
    (f : M →ₗ[R] P) (br : Module.Basis r R P)
    (data : ProjectionSplitEquivData R f br) :
    @ProjectionBasisData R _ M P _ _ _ _ r data.kerIdx _ _
      data.fintype_kerIdx data.decidableEq_kerIdx f br :=
  @projectionBasisData_of_prod R _ M P data.K _ _ _ _
    data.addCommGroup_K data.module_K r data.kerIdx _ _
    data.fintype_kerIdx data.decidableEq_kerIdx f br data.basis_K data.splitEquiv
    data.map_inl data.map_inr

/-- A column reindexing and a basis in which the range restriction has
matrix `[I 0]` relative to the given range basis. -/
structure SmithRangeSplitBasisData
    (R : Type u) [CommRing R]
    {m n r : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (A : Matrix m n R)
    (br : Module.Basis r R (LinearMap.range (Matrix.toLin' A))) :
    Type (u + 1) where
  kerIdx : Type u
  fintype_kerIdx : Fintype kerIdx
  decidableEq_kerIdx : DecidableEq kerIdx
  colEquiv : n ≃ r ⊕ kerIdx
  colBasis : Module.Basis (r ⊕ kerIdx) R (n → R)
  rangeRestrict_matrix :
    @LinearMap.toMatrix R _ r (r ⊕ kerIdx)
        (@instFintypeSum r kerIdx _ fintype_kerIdx) _
        (@instDecidableEqSum r kerIdx _ decidableEq_kerIdx)
        _ _ _ _ _ _ colBasis br (Matrix.toLin' A).rangeRestrict =
      Matrix.leftProjection (R := R) (n := r) (κ := kerIdx)

/-- A projection-compatible basis and a column reindexing give a basis in
which the matrix of the range restriction is `[I 0]`. -/
noncomputable def smithRangeSplitBasisData_of_projectionBasisData
    {R : Type u} [CommRing R]
    {m n r k : Type u} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype k] [DecidableEq k]
    (A : Matrix m n R)
    (br : Module.Basis r R (LinearMap.range (Matrix.toLin' A)))
    (colEquiv : n ≃ r ⊕ k)
    (data :
      ProjectionBasisData (k := k) R (Matrix.toLin' A).rangeRestrict br) :
    SmithRangeSplitBasisData R A br where
  kerIdx := k
  fintype_kerIdx := inferInstance
  decidableEq_kerIdx := inferInstance
  colEquiv := colEquiv
  colBasis := data.basis
  rangeRestrict_matrix :=
    toMatrix_projectionBasisData_eq_leftProjection (Matrix.toLin' A).rangeRestrict br data

/-- Pull back the product basis along a splitting of the range restriction
to put its matrix in the form `[I 0]` under the given column reindexing. -/
noncomputable def smithRangeSplitBasisData_of_projectionSplitEquivData
    {R : Type u} [CommRing R]
    {m n r : Type u} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix m n R)
    (br : Module.Basis r R (LinearMap.range (Matrix.toLin' A)))
    (data :
      ProjectionSplitEquivData R (Matrix.toLin' A).rangeRestrict br)
    (colEquiv : n ≃ r ⊕ ProjectionSplitEquivData.kerIdx data) :
    SmithRangeSplitBasisData R A br :=
  @smithRangeSplitBasisData_of_projectionBasisData R _ m n r data.kerIdx
    _ _ _ _ _ _ data.fintype_kerIdx data.decidableEq_kerIdx A br colEquiv
    (projectionBasisData_of_splitEquivData (Matrix.toLin' A).rangeRestrict br data)

private theorem hasSmithNormalForm_of_range_snf_and_split
    {R : Type u} [CommRing R]
    {m n r k : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Fintype r] [DecidableEq r]
    [Fintype k] [DecidableEq k]
    (A : Matrix m n R)
    (br : Module.Basis r R (LinearMap.range (Matrix.toLin' A)))
    (hIncl :
      HasSmithNormalForm
        (LinearMap.toMatrix br (Pi.basisFun R m)
          (LinearMap.range (Matrix.toLin' A)).subtype))
    (colEquiv : n ≃ r ⊕ k)
    (colBasis : Module.Basis (r ⊕ k) R (n → R))
    (hProjection :
      LinearMap.toMatrix colBasis br (Matrix.toLin' A).rangeRestrict =
        Matrix.leftProjection (R := R) (n := r) (κ := k)) :
    HasSmithNormalForm A := by
  classical
  let Acol : Matrix m (r ⊕ k) R :=
    LinearMap.toMatrix br (Pi.basisFun R m)
        (LinearMap.range (Matrix.toLin' A)).subtype *
      LinearMap.toMatrix colBasis br (Matrix.toLin' A).rangeRestrict
  have hAcol_append :
      Acol =
        Matrix.appendZeroCols (κ := k)
          (LinearMap.toMatrix br (Pi.basisFun R m)
            (LinearMap.range (Matrix.toLin' A)).subtype) := by
    dsimp only [Acol]
    rw [hProjection]
    exact Matrix.mul_leftProjection _
  have hAcol_smith : HasSmithNormalForm Acol := by
    rw [hAcol_append]
    exact hasSmithNormalForm_appendZeroCols (κ := k) hIncl
  let bStdCol := (Pi.basisFun R n).reindex colEquiv
  have hAcol_factor :
      LinearMap.toMatrix colBasis (Pi.basisFun R m) (Matrix.toLin' A) = Acol := by
    have hfactor :=
      linearMap_toMatrix_eq_range_subtype_mul_rangeRestrict
        (R := R) (bm := colBasis) (bn := Pi.basisFun R m)
        (f := Matrix.toLin' A) (br := br)
    exact hfactor
  have hAcol_basis :
      Acol =
        Matrix.reindex (Equiv.refl m) colEquiv A *
          bStdCol.toMatrix colBasis := by
    have hchange :
        LinearMap.toMatrix colBasis (Pi.basisFun R m) (Matrix.toLin' A) =
          LinearMap.toMatrix bStdCol (Pi.basisFun R m) (Matrix.toLin' A) *
            bStdCol.toMatrix colBasis := by
      simpa [bStdCol] using
        (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
          colBasis bStdCol (Pi.basisFun R m) (Pi.basisFun R m) (Matrix.toLin' A)).symm
    have hstd :
        LinearMap.toMatrix bStdCol (Pi.basisFun R m) (Matrix.toLin' A) =
          Matrix.reindex (Equiv.refl m) colEquiv A := by
      simpa [bStdCol] using
        toMatrix_reindex_standard_domain_eq_reindex A colEquiv
    rw [← hAcol_factor, hchange, hstd]
  have hReindexed :
      HasSmithNormalForm (Matrix.reindex (Equiv.refl m) colEquiv A) := by
    have hAcol_transport :
        Acol =
          (1 : Matrix m m R) * Matrix.reindex (Equiv.refl m) colEquiv A *
            bStdCol.toMatrix colBasis := by
      simpa [Matrix.mul_assoc] using hAcol_basis
    exact smith_transport_twoSidedUnits
      (1 : Matrix m m R) (bStdCol.toMatrix colBasis)
      (Matrix.reindex (Equiv.refl m) colEquiv A) Acol
      gaussInvertibleMatrix_one (gaussInvertibleMatrix_basis_toMatrix bStdCol colBasis)
      hAcol_transport hAcol_smith
  have hBack := hasSmithNormalForm_reindex (R := R) (m := m) (n := r ⊕ k)
    (m' := m) (n' := n) (Equiv.refl m) colEquiv.symm hReindexed
  simpa [Matrix.reindex_apply] using hBack

/--
If the column-side range restriction is split as `[I 0]`, then the original
matrix inherits the Smith witness for its range inclusion.
-/
theorem hasSmithNormalForm_of_range_snf_and_splitBasis
    {R : Type u} [CommRing R]
    {m n r : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Fintype r] [DecidableEq r]
    (A : Matrix m n R)
    (br : Module.Basis r R (LinearMap.range (Matrix.toLin' A)))
    (hIncl :
      HasSmithNormalForm
        (LinearMap.toMatrix br (Pi.basisFun R m)
          (LinearMap.range (Matrix.toLin' A)).subtype))
    (split : SmithRangeSplitBasisData R A br) :
    HasSmithNormalForm A :=
  @hasSmithNormalForm_of_range_snf_and_split R _ m n r split.kerIdx
    _ _ _ _ _ _ _ _ split.fintype_kerIdx split.decidableEq_kerIdx A br hIncl
    split.colEquiv split.colBasis split.rangeRestrict_matrix

/-- Smith bases of a matrix map's range inclusion with adjacent divisibility,
together with a product splitting and column reindexing, give attainable
Smith normal form for the matrix. -/
theorem hasSmithNormalForm_of_basisSmithNormalForm_and_projectionSplit
    {R : Type u} [CommRing R]
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R)
    {rank : ℕ}
    (snf :
      Module.Basis.SmithNormalForm
        (LinearMap.range (Matrix.toLin' A)) m rank)
    (hchain : ∀ k : Fin rank, (hnext : (k : Nat) + 1 < rank) →
      snf.a k ∣ snf.a ⟨(k : Nat) + 1, hnext⟩)
    (split :
      ProjectionSplitEquivData R (Matrix.toLin' A).rangeRestrict
        (snf.bN.reindex (pidSmithRankEquiv rank)))
    (colEquiv : n ≃ ULift.{u, 0} (Fin rank) ⊕ split.kerIdx) :
    HasSmithNormalForm A := by
  classical
  let br := snf.bN.reindex (pidSmithRankEquiv rank)
  have hIncl :
      HasSmithNormalForm
        (LinearMap.toMatrix br (Pi.basisFun R m)
          (LinearMap.range (Matrix.toLin' A)).subtype) := by
    simpa [br] using
      hasSmithNormalForm_subtype_matrix_of_basisSmithNormalForm
        (R := R) (M := (m → R)) (ι := m)
        (N := LinearMap.range (Matrix.toLin' A))
        (b := Pi.basisFun R m) (snf := snf) hchain
  let splitData :=
    smithRangeSplitBasisData_of_projectionSplitEquivData
      (A := A) (br := br) split colEquiv
  exact hasSmithNormalForm_of_range_snf_and_splitBasis
    (A := A) (br := br) hIncl splitData

/-- Over a PID, Smith bases of the range inclusion with adjacent divisibility
give attainable Smith normal form for the original matrix. -/
theorem hasSmithNormalForm_of_basisSmithNormalForm
    {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R)
    {rank : ℕ}
    (snf :
      Module.Basis.SmithNormalForm
        (LinearMap.range (Matrix.toLin' A)) m rank)
    (hchain : ∀ k : Fin rank, (hnext : (k : Nat) + 1 < rank) →
      snf.a k ∣ snf.a ⟨(k : Nat) + 1, hnext⟩) :
    HasSmithNormalForm A := by
  classical
  let br := snf.bN.reindex (pidSmithRankEquiv rank)
  let split := projectionSplitEquivDataOfRangeRestrictPid (R := R) (A := A) br
  let colEquiv := colEquivOfProjectionSplitEquivData (R := R) (A := A) br split
  exact hasSmithNormalForm_of_basisSmithNormalForm_and_projectionSplit
    (A := A) (snf := snf) hchain split colEquiv

/-- Over a PID, a Smith basis of the range inclusion with ordered invariant
factors gives attainable Smith normal form for the original matrix. -/
theorem hasSmithNormalForm_of_basisSmithNormalFormWithChain
    {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R)
    {rank : ℕ}
    (snf :
      SmithNormalFormWithChain
        (LinearMap.range (Matrix.toLin' A)) m rank) :
    HasSmithNormalForm A :=
  hasSmithNormalForm_of_basisSmithNormalForm
    (A := A) (snf := snf.snf) (finDividesChain_adjacent snf.chain)

section FrameworkRoute

private lemma gaussInvertibleMatrix_perm
    {R : Type u} [Semiring R]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    GaussInvertibleMatrix
      (((Equiv.toPEquiv σ).toMatrix : Matrix ι ι R)) := by
  refine ⟨((Equiv.toPEquiv σ.symm).toMatrix : Matrix ι ι R), ?_, ?_⟩
  · have h :=
      (PEquiv.toMatrix_trans (Equiv.toPEquiv σ.symm) (Equiv.toPEquiv σ)
        (α := R)).symm
    simpa [← Equiv.toPEquiv_trans, Equiv.symm_trans_self] using h
  · have h :=
      (PEquiv.toMatrix_trans (Equiv.toPEquiv σ) (Equiv.toPEquiv σ.symm)
        (α := R)).symm
    simpa [← Equiv.toPEquiv_trans, Equiv.self_trans_symm] using h

private lemma swap_headTail_entry₁₁
    {α : Type u} [Fintype α] [DecidableEq α] [LinearOrder α] [Nonempty α]
    (a : α) (i : Unit) :
  (Equiv.swap (headElem (α := α)) a)
      ((headTailEquiv (α := α)).symm (Sum.inl i)) = a := by
  cases i
  simp

private lemma swap_headTail_entry₂₂
    {α : Type u} [Fintype α] [DecidableEq α] [LinearOrder α] [Nonempty α]
    (a : α) (i : { x : α // x ≠ headElem (α := α) }) :
    (Equiv.swap (headElem (α := α)) a)
      ((headTailEquiv (α := α)).symm (Sum.inr i)) =
        (Equiv.swap (headElem (α := α)) a) i.1 := by
  simp

/-- Attainable Smith normal form gives invertible factors putting a matrix in
Smith descent form on nonempty axes. -/
theorem exists_smith_descent_step_of_hasSmithNormalForm
    {R : Type u} [CommSemiring R]
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    {A : Matrix m n R} (hA : HasSmithNormalForm A) :
    ∃ P : Matrix m m R, ∃ Q : Matrix n n R,
      GaussInvertibleMatrix P ∧
      GaussInvertibleMatrix Q ∧
      SmithDescentReady R m n (P * A * Q) := by
  classical
  rcases hA with ⟨P₀, Q₀, D, hP₀, hQ₀, hD, hEq⟩
  rcases hD with ⟨data⟩
  by_cases hcard0 : data.card = 0
  · refine ⟨P₀, Q₀, hP₀, hQ₀, ?_⟩
    have hDzero := data.eq_zero_of_card_eq_zero hcard0
    have hPAQ_zero : P₀ * A * Q₀ = 0 := by
      rw [← hEq, hDzero]
    rw [hPAQ_zero]
    exact smithDescentReady_of_zero R m n
  · have hcard : 0 < data.card := Nat.pos_of_ne_zero hcard0
    let k₀ : data.r := data.order ⟨0, hcard⟩
    let row₀ : m := data.row k₀
    let col₀ : n := data.col k₀
    let σr : Equiv.Perm m := Equiv.swap (headElem (α := m)) row₀
    let σc : Equiv.Perm n := Equiv.swap (headElem (α := n)) col₀
    let Pr : Matrix m m R := (Equiv.toPEquiv σr).toMatrix
    let Qc : Matrix n n R := (Equiv.toPEquiv σc).toMatrix
    have hPr : GaussInvertibleMatrix Pr := by
      simpa [Pr] using gaussInvertibleMatrix_perm (R := R) σr
    have hQc : GaussInvertibleMatrix Qc := by
      simpa [Qc] using gaussInvertibleMatrix_perm (R := R) σc
    have hready : SmithDescentReady R m n (Pr * D * Qc) := by
      dsimp [SmithDescentReady]
      refine ⟨data.diag k₀, ?_, ?_, ?_, ?_⟩
      · ext i j
        cases i
        cases j
        simpa [Pr, Qc, σr, σc, k₀, row₀, col₀,
          PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
          Matrix.toBlocks₁₁, Matrix.reindex_apply, swap_headTail_entry₁₁]
          using data.entry_diag k₀
      · ext i j
        have hzero : D (σr (headElem (α := m))) (σc j.1) = 0 := by
          apply data.entry_zero
          intro k
          by_cases hk : k = k₀
          · subst k
            right
            have hσhead : σc (headElem (α := n)) = col₀ := by
              simp [σc, col₀]
            have hcol_ne : σc j.1 ≠ col₀ := by
              intro h
              have hj : j.1 = headElem (α := n) := σc.injective (by
                simpa [hσhead] using h)
              exact j.2 hj
            exact fun h => hcol_ne h.symm
          · left
            intro hrow
            have hrow' : data.row k = data.row k₀ := by
              simpa [σr, row₀] using hrow
            exact hk (data.row_injective hrow')
        cases i
        simpa [Pr, Qc, σr, σc, Matrix.toBlocks₁₂, Matrix.reindex_apply,
          PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
          headTailEquiv_symm_apply_inl, headTailEquiv_symm_apply_inr]
          using hzero
      · ext i j
        have hzero : D (σr i.1) (σc (headElem (α := n))) = 0 := by
          apply data.entry_zero
          intro k
          by_cases hk : k = k₀
          · subst k
            left
            have hσhead : σr (headElem (α := m)) = row₀ := by
              simp [σr, row₀]
            have hrow_ne : σr i.1 ≠ row₀ := by
              intro h
              have hi : i.1 = headElem (α := m) := σr.injective (by
                simpa [hσhead] using h)
              exact i.2 hi
            exact fun h => hrow_ne h.symm
          · right
            intro hcol
            have hcol' : data.col k = data.col k₀ := by
              simpa [σc, col₀] using hcol
            exact hk (data.col_injective hcol')
        cases j
        simpa [Pr, Qc, σr, σc, Matrix.toBlocks₂₁, Matrix.reindex_apply,
          PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
          headTailEquiv_symm_apply_inl, headTailEquiv_symm_apply_inr]
          using hzero
      · intro i j
        have hdiv : data.diag k₀ ∣ D (σr i.1) (σc j.1) := by
          by_cases hpos :
              ∃ k : data.r, data.row k = σr i.1 ∧ data.col k = σc j.1
          · rcases hpos with ⟨k, hrow, hcol⟩
            have hentry : D (σr i.1) (σc j.1) = data.diag k := by
              rw [← hrow, ← hcol]
              exact data.entry_diag k
            rw [hentry]
            simpa [k₀] using
              data.first_dvd hcard (data.order.symm k)
          · have hzero : D (σr i.1) (σc j.1) = 0 := by
              apply data.entry_zero
              intro k
              by_cases hrow : data.row k = σr i.1
              · right
                intro hcol
                exact hpos ⟨k, hrow, hcol⟩
              · left
                exact hrow
            rw [hzero]
            exact dvd_zero _
        simpa [Pr, Qc, σr, σc, Matrix.toBlocks₂₂, Matrix.reindex_apply,
          PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
          headTailEquiv_symm_apply_inr]
          using hdiv
    refine ⟨Pr * P₀, Q₀ * Qc, hPr.mul hP₀, hQ₀.mul hQc, ?_⟩
    have hrewrite : (Pr * P₀) * A * (Q₀ * Qc) = Pr * D * Qc := by
      calc
        (Pr * P₀) * A * (Q₀ * Qc) = Pr * (P₀ * A * Q₀) * Qc := by
          simp [Matrix.mul_assoc]
        _ = Pr * D * Qc := by
          rw [← hEq]
    simpa [hrewrite] using hready

/-- Smith bases of the range inclusion and a splitting of the range
restriction give attainable Smith normal form over a principal ideal domain. -/
private theorem exists_smith_normal_form_pid_bridge_direct
    {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R) :
    HasSmithNormalForm A := by
  classical
  obtain ⟨rank, ⟨snf⟩⟩ :=
    Submodule.exists_smithNormalFormWithChain
      (R := R) (b := Pi.basisFun R m)
      (N := LinearMap.range (Matrix.toLin' A))
  exact hasSmithNormalForm_of_basisSmithNormalFormWithChain
    (A := A) (rank := rank) snf

/-- For each matrix over a PID with nonempty finite ordered axes, choose
invertible factors which put the matrix in Smith descent form. -/
noncomputable def smithStepOracle_pid
    {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (m n : Type u) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] :
    SmithStepOracle R m n := by
  classical
  let step (A : Matrix m n R) :=
    exists_smith_descent_step_of_hasSmithNormalForm
      (exists_smith_normal_form_pid_bridge_direct (R := R) A)
  exact
    { P := fun A => Classical.choose (step A)
      Q := fun A => Classical.choose (Classical.choose_spec (step A))
      invertible_P := by
        intro A
        exact (Classical.choose_spec (Classical.choose_spec (step A))).1
      invertible_Q := by
        intro A
        exact (Classical.choose_spec (Classical.choose_spec (step A))).2.1
      descentReady := by
        intro A
        exact (Classical.choose_spec (Classical.choose_spec (step A))).2.2 }

/-- Every rectangular matrix on finite, linearly ordered axes over a PID
admits invertible left and right factors taking it to Smith normal form, with
successive pivots ordered by divisibility. -/
theorem exists_smith_normal_form
    {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R) :
    HasSmithNormalForm A := by
  exact exists_smith_normal_form_framework_oracle
    (R := R)
    (fun {p q} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
      [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q] =>
        smithStepOracle_pid (R := R) p q)
    A

end FrameworkRoute

end MatDecompFormal.Instances
