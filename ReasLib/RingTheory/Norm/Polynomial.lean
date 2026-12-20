/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/NormTrace.lean
-/

module

public import Mathlib.Tactic.ScopedNS
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-! # Polynomial matrices, determinants and polynomial norms
-/

@[expose] public section

open LinearMap (mul)
open Polynomial TensorProduct Algebra Module Matrix Finset
open Algebra.TensorProduct hiding mul

section Lemmas

/-- The next-to-leading coefficient of the constant polynomial `1` is `0`. -/
@[simp] theorem Polynomial.nextCoeff_one (R : Type*) [Semiring R] : nextCoeff (1 : R[X]) = 0 :=
  nextCoeff_C_eq_zero 1

/-- The `n`-th coefficient of an integer scalar multiple `i • p` is `i` times the `n`-th
coefficient of `p`. -/
@[simp] theorem Polynomial.coeff_zsmul {R : Type*} [Ring R] (i : ℤ) (p : R[X]) (n : ℕ) :
    (i • p).coeff n = i • p.coeff n := rfl

/-- The characteristic polynomial of the zero endomorphism of a finite free `R`-module `M` is
`X ^ finrank R M`. -/
@[simp] theorem LinearMap.charpoly_zero_of_free (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Free R M] [Module.Finite R M] : (0 : End R M).charpoly = X ^ Module.finrank R M := by
  nontriviality R; simp

/-- The characteristic polynomial of the scalar endomorphism `r • 1` on a finite free `R`-module
is `(X - r) ^ finrank R M`. -/
@[simp] theorem LinearMap.charpoly_smul_one {R : Type*} (M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [Free R M] [Module.Finite R M] (r : R) :
    (r • 1 : End R M).charpoly = (X - C r) ^ finrank R M := by
  simpa [← sub_eq_add_neg] using charpoly_sub_smul (M := M) 0 (-r)

/-- The characteristic polynomial of the scalar endomorphism `r • id` on a finite free
`R`-module is `(X - r) ^ finrank R M`. -/
@[simp] theorem LinearMap.charpoly_smul_id {R : Type*} (M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [Free R M] [Module.Finite R M] (r : R) :
    (r • LinearMap.id : M →ₗ[R] M).charpoly = (X - C r) ^ finrank R M := charpoly_smul_one M r

end Lemmas

/-- Bundled-morphism version of `Matrix.det_det`: applying the ring-hom-class element `f` to the
determinant of `M : Matrix m m S` and then taking the determinant in `Matrix n n R` agrees with
the determinant of the block matrix obtained by entrywise application of `f`. -/
theorem Matrix.det_det_of_ringHomClass {R S n m : Type*} [CommRing R] [CommRing S] (M : Matrix m m S)
    [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
    {F : Type*} [FunLike F S (Matrix n n R)] [RingHomClass F S (Matrix n n R)] (f : F) :
    (f M.det).det = ((M.map f).comp m m n n R).det := M.det_det (RingHomClass.toRingHom f)

/-- The lifted ring hom `f.polyToMatrix : A[X] → Matrix n n R[X]` sends a constant polynomial
`C r` to the constant matrix-polynomial whose entries are `f r` mapped through `C`. -/
@[simp] theorem RingHom.polyToMatrix_C {R A : Type*} [CommSemiring R] [Semiring A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* Matrix n n R) (r : A) :
    f.polyToMatrix (C r) = (f r).map C := by
  simp [RingHom.polyToMatrix]

/-- The lifted ring hom `f.polyToMatrix` sends the indeterminate `X` to the scalar matrix-
polynomial `X • 1`. -/
@[simp] theorem RingHom.polyToMatrix_X {R A : Type*} [CommSemiring R] [Semiring A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* Matrix n n R) :
    f.polyToMatrix X = (X : R[X]) • 1 := by
  simp [RingHom.polyToMatrix, Matrix.smul_one_eq_diagonal]

/-- Lift an `R`-algebra hom `f : A →ₐ[R] Matrix n n R` to an `R`-algebra hom
`A[X] →ₐ[R] Matrix n n R[X]` by applying `f` to each coefficient. -/
noncomputable def AlgHom.polyToMatrix {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →ₐ[R] Matrix n n R) :
    A[X] →ₐ[R] Matrix n n R[X] where
  __ := f.toRingHom.polyToMatrix
  commutes' r := by simp

/-- The underlying function of `f.polyToMatrix` (as an `AlgHom`) coincides with the underlying
function of the lift of `f` as a ring hom. -/
@[simp] theorem AlgHom.coe_polyToMatrix {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →ₐ[R] Matrix n n R) :
    ⇑(f.polyToMatrix) = (f : _ →+* _).polyToMatrix := rfl

namespace Polynomial

/-- The `(i,j)`-entry of `f.polyToMatrix p` has `k`-th coefficient equal to the `(i,j)`-entry
of `f` applied to the `k`-th coefficient of `p`. -/
@[simp] theorem coeff_polyToMatrix {R A : Type*} [CommSemiring R] [Semiring A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* Matrix n n R) (p : A[X]) (i j : n) (k : ℕ) :
    (f.polyToMatrix p i j).coeff k = f (p.coeff k) i j := by
  rw [p.as_sum_range]
  simp only [← C_mul_X_pow_eq_monomial, map_sum, map_mul, RingHom.polyToMatrix_C, map_pow,
    RingHom.polyToMatrix_X, smul_pow, one_pow, Algebra.mul_smul_comm, mul_one, Matrix.sum_apply,
    Matrix.smul_apply, map_apply, smul_eq_mul, X_pow_mul_C, finsetSum_coeff, coeff_C_mul,
    coeff_X_pow, mul_ite, mul_zero, sum_ite_eq, mem_range, Order.lt_add_one_iff]
  split_ifs <;> simp

/-- Each entry of `f.polyToMatrix p` has `natDegree` at most that of `p`. -/
@[simp] theorem natDegree_polyToMatrix_le {R A : Type*} [CommSemiring R] [Semiring A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* Matrix n n R) (p : A[X]) (i j : n) :
    (f.polyToMatrix p i j).natDegree ≤ p.natDegree := by
  simp +contextual [natDegree_le_iff_coeff_eq_zero, p.coeff_eq_zero_of_natDegree_lt]

/-- If `p` is monic, every diagonal entry of `f.polyToMatrix p` is monic. -/
@[simp] theorem Monic.polyToMatrix {R A : Type*} [CommRing R] [Semiring A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* Matrix n n R) {p : A[X]} (hp : p.Monic)
    (i : n) : (f.polyToMatrix p i i).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (natDegree_polyToMatrix_le ..) (by simp [hp])

/-- If `p` is monic and the base ring is nontrivial, every diagonal entry of `f.polyToMatrix p`
has the same `natDegree` as `p`. -/
@[simp] theorem Monic.natDegree_polyToMatrix {R A : Type*} [CommRing R] [Nontrivial R] [Semiring A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* Matrix n n R) {p : A[X]} (hp : p.Monic)
    (i : n) : (f.polyToMatrix p i i).natDegree = p.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_polyToMatrix_le ..) (by simp [hp])

/-- If `p` is monic, the next-to-leading coefficient of any diagonal entry of `f.polyToMatrix p`
is the corresponding diagonal entry of `f` applied to the next-to-leading coefficient of `p`. -/
@[simp] theorem Monic.nextCoeff_polyToMatrix {R A : Type*} [CommRing R] [Semiring A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* Matrix n n R) {p : A[X]} (hp : p.Monic)
    (i : n) : (f.polyToMatrix p i i).nextCoeff = f p.nextCoeff i i := by
  nontriviality R
  simp only [nextCoeff, hp, natDegree_polyToMatrix, natDegree_eq_zero, coeff_polyToMatrix,
    apply_ite, map_zero, Matrix.ite_apply, Matrix.zero_apply, ite_eq_left_iff, ite_eq_right_iff]
  grind [hp.natDegree_eq_zero]

/-- If `p` is monic of positive degree, every off-diagonal entry of `f.polyToMatrix p` has
strictly smaller `natDegree` than `p`. -/
@[simp] theorem Monic.natDegree_polyToMatrix_lt_of_ne {R A : Type*} [CommRing R] [Semiring A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* Matrix n n R) {p : A[X]}
    (hp : p.Monic) (hp0 : p.natDegree ≠ 0) {i j : n} (h : i ≠ j) :
    (f.polyToMatrix p i j).natDegree < p.natDegree := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · simpa [Subsingleton.elim (_ : R[X]) 0, pos_iff_ne_zero]
  refine (natDegree_polyToMatrix_le f p i j).lt_of_ne fun hfp ↦ ?_
  suffices f (p.coeff p.natDegree) i j = 0 by
    rw [← hfp, ← coeff_polyToMatrix, ← leadingCoeff.eq_1, leadingCoeff_eq_zero] at this
    simp [this, hp0.symm] at hfp
  simp [hp, h]

/-- Successor form of `Monic.natDegree_polyToMatrix_lt_of_ne`. -/
theorem Monic.natDegree_polyToMatrix_add_one_le_of_ne
    {R A : Type*} [CommRing R] [Semiring A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* Matrix n n R) {p : A[X]}
    (hp : p.Monic) (hp0 : p.natDegree ≠ 0) {i j : n} (h : i ≠ j) :
    (f.polyToMatrix p i j).natDegree + 1 ≤ p.natDegree :=
  Nat.lt_iff_add_one_le.mp (hp.natDegree_polyToMatrix_lt_of_ne f hp0 h)

/-- The determinant of `f.polyToMatrix p` has `natDegree` at most `(card n) * p.natDegree`. -/
@[simp] theorem natDegree_det_polyToMatrix_le {R A : Type*} [CommRing R] [Semiring A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* Matrix n n R) (p : A[X]) :
    (f.polyToMatrix p).det.natDegree ≤ Fintype.card n * p.natDegree := by
  grw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun _ _ ↦ (natDegree_smul_le _ _).trans ?_
  grw [natDegree_prod_le, sum_le_sum (fun _ _ ↦ natDegree_polyToMatrix_le ..), sum_const,
    card_univ, smul_eq_mul]

/-- The leading coefficient (in degree `(card n) * p.natDegree`) of the determinant of
`f.polyToMatrix p` is the determinant of the matrix `f p.leadingCoeff`. -/
@[simp] theorem coeff_det_polyToMatrix_natDegree_prod_card {R A : Type*} [CommRing R] [Semiring A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* Matrix n n R) (p : A[X]) :
    (f.polyToMatrix p).det.coeff (Fintype.card n * p.natDegree) = (f p.leadingCoeff).det := by
  rw [det_apply, det_apply, finsetSum_coeff]
  convert sum_congr rfl fun _ _ ↦ coeff_smul ..
  simpa [← card_univ] using
    (coeff_prod_of_natDegree_le _ _ _ fun _ _  ↦ natDegree_polyToMatrix_le ..).symm

/-- For monic `p`, the coefficient of `det (f.polyToMatrix p)` in the expected top degree
`(card n) * p.natDegree` is `1`. -/
theorem Monic.coeff_det_polyToMatrix {R A : Type*} [CommRing R] [Semiring A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* Matrix n n R) {p : A[X]} (hp : p.Monic) :
    (f.polyToMatrix p).det.coeff (Fintype.card n * p.natDegree) = 1 := by simp [hp]

/-- For monic `p`, the determinant of `f.polyToMatrix p` is monic. -/
@[simp] theorem Monic.det_polyToMatrix {R A : Type*} [CommRing R] [Semiring A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* Matrix n n R) {p : A[X]} (hp : p.Monic) :
    (f.polyToMatrix p).det.Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (natDegree_det_polyToMatrix_le ..) (by simp [hp])

/-- For monic `p` over a nontrivial ring, the determinant of `f.polyToMatrix p` has
`natDegree` exactly `(card n) * p.natDegree`. -/
@[simp] theorem Monic.natDegree_det_polyToMatrix
    {R A : Type*} [CommRing R] [Nontrivial R] [Semiring A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* Matrix n n R) {p : A[X]} (hp : p.Monic) :
    (f.polyToMatrix p).det.natDegree = Fintype.card n * p.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_det_polyToMatrix_le ..) (by simp [hp])

/-- For monic `p`, the next-to-leading coefficient of `det (f.polyToMatrix p)` equals the trace
of the matrix `f p.nextCoeff`. -/
@[simp] theorem Monic.nextCoeff_det_polyToMatrix {R A : Type*} [CommRing R] [Semiring A]
    {n : Type*} [DecidableEq n] [Fintype n] (f : A →+* Matrix n n R) {p : A[X]} (hp : p.Monic) :
    (f.polyToMatrix p).det.nextCoeff = (f p.nextCoeff).trace := by
  nontriviality R
  have := hp.natDegree_det_polyToMatrix f
  obtain hp0 | hp0 := eq_zero_or_pos (f.polyToMatrix p).det.natDegree
  · rw [this, mul_eq_zero, Fintype.card_eq_zero_iff, hp.natDegree_eq_zero] at hp0
    obtain hp0 | rfl := hp0 <;> simp
  have hnp := mul_pos_iff.mp (this ▸ hp0)
  nth_rw 1 [nextCoeff_of_natDegree_pos hp0, det_apply, finsetSum_coeff]
  simp_rw [Units.smul_def, coeff_zsmul]
  rw [sum_eq_single 1 (fun σ _ hσ ↦ ?_) (by simp)]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Equiv.Perm.coe_one, id_eq, one_smul]
    have : (f.polyToMatrix p).det.natDegree = (∏ x, f.polyToMatrix p x x).natDegree := by
      simp [this, natDegree_prod_of_monic, hp]
    rw [this, ← nextCoeff_of_natDegree_pos (by grind), nextCoeff_prod _ _ (by simp [hp])]
    simp [hp.nextCoeff_polyToMatrix, Matrix.trace]
  · rw [← Units.smul_def, smul_eq_zero_iff_eq, this]
    refine coeff_eq_zero_of_natDegree_lt <| Nat.lt_sub_of_add_lt ?_
    obtain ⟨i, his, j, hjs, hij⟩ := one_lt_card.mp (σ.one_lt_card_support_of_ne_one hσ)
    rw [Equiv.Perm.mem_support] at his hjs
    have hn := (σ.two_le_card_support_of_ne_one hσ).trans (card_le_univ _)
    grw [natDegree_prod_le, Nat.lt_iff_add_one_le, ← sum_erase_add (a := i) (h := by simp),
      add_assoc (Finset.sum _ _), add_right_comm, ← sum_erase_add (a := j) (h := by grind),
      add_assoc (Finset.sum _ _), sum_le_sum fun _ _ ↦ natDegree_polyToMatrix_le ..,
      sum_const, card_erase_of_mem (by grind), card_erase_of_mem (by grind), card_univ,
      nsmul_eq_mul, hp.natDegree_polyToMatrix_add_one_le_of_ne f (by grind) his,
      hp.natDegree_polyToMatrix_add_one_le_of_ne f (by grind) hjs, ← add_one_mul, ← add_one_mul]
    grind

/-! Open `Polynomial.Coefficients` to act through the map on coefficients
while keeping the indeterminate fixed. -/
scoped[Polynomial.Coefficients] attribute [instance] Polynomial.algebra

open scoped Polynomial.Coefficients

/-- Under the coefficientwise `Algebra R[X] S[X]` instance, the algebra map sends `X` to `X`. -/
theorem algebraMap_X (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S] :
    algebraMap R[X] S[X] X = X := by simp

/-- Under the coefficientwise `Algebra R[X] S[X]` instance, the algebra map sends `X ^ n` to `X ^ n`. -/
theorem algebraMap_X_pow (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S] (n : ℕ) :
    algebraMap R[X] S[X] (X ^ n) = X ^ n := by simp

/-- The `R[X]`-algebra isomorphism `R[X] ⊗[R] S ≃ S[X]` sending `X ⊗ 1 ↦ X` and `1 ⊗ s ↦ C s`,
witnessing that `S[X]` is the polynomial algebra over `S` realized as the base change of `R[X]`
along `R → S`. -/
noncomputable def tensorEquiv (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S] :
    R[X] ⊗[R] S ≃ₐ[R[X]] S[X] :=
  .ofAlgHom (lift (ofId _ _) CAlgHom (by simp [commute_iff_eq, Polynomial.ext_iff, commutes]))
    { __ := eval₂AlgHom includeRight (X ⊗ₜ 1) (by simp [commute_iff_eq])
      commutes' p := by
        rw [p.as_sum_support]
        simp [C_mul_X_pow_eq_monomial] }
    (AlgHom.restrictScalars_injective R <| algHom_ext' (by ext; simp) (by simp))
    (by ext; simp)

/-- Image of an elementary tensor `X ^ n ⊗ s` under `tensorEquiv`. -/
@[simp] theorem tensorEquiv_X_pow_tmul (R : Type*) {S : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] (n : ℕ) (s : S) : tensorEquiv R S ((X ^ n) ⊗ₜ s) = C s * X ^ n := by
  simp [tensorEquiv]

/-- Image of an elementary tensor `X ⊗ s` under `tensorEquiv`. -/
@[simp] theorem tensorEquiv_X_tmul (R : Type*) {S : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] (s : S) : tensorEquiv R S (X ⊗ₜ s) = C s * X := by
  simp [tensorEquiv]

/-- Image of a constant elementary tensor `C r ⊗ s` under `tensorEquiv`. -/
@[simp] theorem tensorEquiv_C_tmul {R S : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] (r : R) (s : S) : tensorEquiv R S (C r ⊗ₜ s) = C (r • s) := by
  simp [tensorEquiv, Algebra.smul_def]

/-- Image of a constant elementary tensor `1 ⊗ s` under `tensorEquiv`. -/
@[simp] theorem tensorEquiv_1_tmul (R : Type*) {S : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] (s : S) : tensorEquiv R S (1 ⊗ₜ s) = C s := by
  simp [tensorEquiv]

/-- Inverse image of a constant polynomial `C s` under `tensorEquiv`. -/
@[simp] theorem symm_tensorEquiv_C (R : Type*) {S : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] (s : S) : (tensorEquiv R S).symm (C s) = 1 ⊗ₜ s := by simp [tensorEquiv]

/-- Inverse image of the indeterminate `X` under `tensorEquiv`. -/
@[simp] theorem symm_tensorEquiv_X (R S : Type*) [CommSemiring R] [Semiring S]
    [Algebra R S] : (tensorEquiv R S).symm X = X ⊗ₜ 1 := by simp [tensorEquiv]

/-- The inclusion `S → S[X]` sending `s ↦ monomial 0 s = C s` is a base change of `R → R[X]`,
i.e. `S[X]` is the pushout of `R[X]` and `S` over `R`. -/
theorem isBaseChange (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S] :
    IsBaseChange R[X] ((monomial (R := S) 0).restrictScalars R) :=
  .of_equiv (tensorEquiv R S) (by simp)

/-- An `R`-basis `b` of `S` lifts to an `R[X]`-basis of `S[X]` with the same indexing set,
sending each basis vector to its image under `C : S → S[X]`. -/
noncomputable def basis {R S ι : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (b : Basis ι R S) : Basis ι R[X] S[X] := IsBaseChange.basis b (isBaseChange R S)

/-- The lifted `R[X]`-basis of `S[X]`, as a function, is `C ∘ b : ι → S[X]`. -/
@[simp] theorem coe_basis {R S ι : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (b : Basis ι R S) : ⇑(basis b) = C ∘ b := by ext; simp [basis, IsBaseChange.basis_apply]

/-- The `i`-th coordinate of `C s` in the lifted basis is `C` applied to the `i`-th coordinate
of `s` in the original basis. -/
@[simp] theorem basis_repr_C {R S ι : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (b : Basis ι R S) (s : S) (i : ι) : (basis b).repr (C s) i = C (b.repr s i) :=
  IsBaseChange.basis_repr_comp_apply ..

/-- The `i`-th coordinate of `C s * X ^ n` in the lifted basis is `C (b.repr s i) * X ^ n`. -/
@[simp] theorem basis_repr_C_mul_X_pow {R S ι : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (b : Basis ι R S) (s : S) (n : ℕ) (i : ι) :
    (basis b).repr (C s * X ^ n) i = C (b.repr s i) * X ^ n := by
  rw [← X_pow_mul_C, ← algebraMap_X_pow R, ← Algebra.smul_def, map_smul, Finsupp.smul_apply,
    basis_repr_C, smul_eq_mul, X_pow_mul_C]

/-- The `i`-th coordinate of `C s * X` in the lifted basis is `C (b.repr s i) * X`. -/
@[simp] theorem basis_repr_C_mul_X {R S ι : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (b : Basis ι R S) (s : S) (i : ι) :
    (basis b).repr (C s * X) i = C (b.repr s i) * X := by
  simpa using basis_repr_C_mul_X_pow b s 1 i

/-- This is just `Algebra.norm`, but since the instance `Polynomial.algebra : Algebra R[X] S[X]`
is problematic, it is not a global instance, so this has to be a separate definition. -/
noncomputable def norm (R S : Type*) [CommRing R] [Ring S] [Algebra R S] : S[X] →* R[X] :=
  Algebra.norm R[X]

/-- The left-multiplication matrix of `S[X]` over `R[X]` in the lifted basis, restricted to `R`,
agrees with the lift along `polyToMatrix` of the left-multiplication matrix of `S` over `R`. -/
@[simp] theorem leftMulMatrix_basis {R S ι : Type*} [CommRing R] [Ring S] [Algebra R S]
    [Fintype ι] [DecidableEq ι] (b : Basis ι R S) :
    (leftMulMatrix (basis b)).restrictScalars R = (leftMulMatrix b).polyToMatrix := by
  ext : 2 <;>
  simp [← Matrix.ext_iff, leftMulMatrix_apply, LinearMap.toMatrix_apply, ← map_mul,
    Finsupp.single_apply, one_apply, eq_comm]

/-- Pointwise form of `leftMulMatrix_basis`. -/
@[simp] theorem leftMulMatrix_basis_apply {R S ι : Type*} [CommRing R] [Ring S] [Algebra R S]
    [Fintype ι] [DecidableEq ι] (b : Basis ι R S) (p : S[X]) :
    leftMulMatrix (basis b) p = (leftMulMatrix b).polyToMatrix p :=
  congr($(leftMulMatrix_basis b) p)

/-- The `Polynomial.norm R S` of a polynomial `p : S[X]` is the determinant of the lifted
left-multiplication matrix `(leftMulMatrix b).polyToMatrix p`. -/
theorem norm_of_basis {R S ι : Type*} [CommRing R] [Ring S] [Algebra R S]
    [Fintype ι] [DecidableEq ι] (b : Basis ι R S) (p : S[X]) :
    p.norm R S = ((leftMulMatrix b).polyToMatrix p).det := by
  simp [norm, norm_eq_matrix_det (basis b)]

end Polynomial
