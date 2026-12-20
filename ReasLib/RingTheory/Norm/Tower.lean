/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/NormTrace.lean
-/

module

public import ReasLib.RingTheory.Norm.Polynomial
public import ReasLib.LinearAlgebra.Trace.RestrictScalars
import ReasLib.RingTheory.Ideal.Quotient.Kernel
import ReasLib.RingTheory.Polynomial.FreeQuotient
import ReasLib.Tactic.StacksAttribute

/-! # Characteristic polynomials, trace and norm in algebra towers -/

@[expose] public section

open LinearMap (mul)
open Polynomial TensorProduct Algebra Module Matrix Finset
open Algebra.TensorProduct hiding mul

/-- Over any basis `b` of a finite free `R`-algebra `S`, the characteristic polynomial of the
left-multiplication matrix `leftMulMatrix b x` agrees with that of the linear map
`Algebra.lmul R S x`. -/
theorem Algebra.charpoly_leftMulMatrix_eq_charpoly_mul
    {R S : Type*} [CommRing R] [Ring S] [Algebra R S] [Free R S] [Module.Finite R S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R S) (x : S) :
    (leftMulMatrix b x).charpoly = (mul R S x).charpoly := by
  rw [leftMulMatrix_apply, coe_lmul_eq_mul, LinearMap.charpoly_toMatrix]

/-- Reformulation of `charmatrix` as `X • 1 - M.map C`, useful for computations involving the
characteristic matrix. -/
theorem Matrix.charmatrix_def {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]
    (M : Matrix n n R) : M.charmatrix = (X : R[X]) • 1 - M.map C := by
  ext; simp [charmatrix_apply, diagonal_apply, one_apply]

/-- The polynomial norm of the linear factor `X - C s` over a finite free `R`-algebra `S`
agrees with the characteristic polynomial of left multiplication by `s`. -/
@[simp] theorem Polynomial.norm_X_sub_C (R : Type*) {S : Type*} [CommRing R] [Ring S]
    [Algebra R S] [Free R S] [Module.Finite R S] (s : S) :
    (X - C s).norm R S = (mul R S s).charpoly := by
  have b := Module.finBasis' R S
  rw [norm_of_basis b, ← charpoly_leftMulMatrix_eq_charpoly_mul b]
  simp [Matrix.charpoly, charmatrix_def]

/-- The polynomial norm of a constant polynomial `C s` is `C` applied to the algebra norm of `s`. -/
@[simp] theorem Polynomial.norm_C (R : Type*) {S : Type*} [CommRing R] [Ring S]
    [Algebra R S] (s : S) :
    (C s).norm R S = C (Algebra.norm R s) := by
  by_cases H : Module.Free R S ∧ Module.Finite R S
  · obtain ⟨_, _⟩ := H
    have b := Module.finBasis' R S
    rw [norm_of_basis b, norm_eq_matrix_det b, RingHom.map_det]
    simp
  have hS : ¬ ∃ t : Finset S, Nonempty (Basis t R S) :=
    fun ⟨_, ⟨b⟩⟩ ↦ H ⟨.of_basis b, .of_basis b⟩
  rw [Algebra.norm_eq_one_of_not_exists_basis R hS, map_one]
  let _ := Polynomial.algebra R S
  let _ : Algebra R[X] R := (evalRingHom 0).toAlgebra
  have : IsScalarTower R R[X] R :=
    .of_algebraMap_eq fun r ↦ by simp [RingHom.algebraMap_toAlgebra]
  change Algebra.norm R[X] (C s : S[X]) = 1
  refine Algebra.norm_eq_one_of_not_exists_basis R[X] (S := S[X]) ?_ _
  rintro ⟨t, ⟨b⟩⟩
  refine H ?_
  let e : R ⊗[R[X]] S[X] ≃ₗ[R] S :=
    AlgebraTensorModule.congr (.refl R R) (tensorEquiv R S).symm.toLinearEquiv ≪≫ₗ
      AlgebraTensorModule.cancelBaseChange R R[X] R R S ≪≫ₗ TensorProduct.lid R S
  let b' := (Algebra.TensorProduct.basis R b).map e
  exact ⟨.of_basis b', .of_basis b'⟩

/-- **Stacks 0BII** (generalization).
In a tower `R ⊆ S ⊆ A` of free extensions, with `A` finite over `S` and over `R`, the
characteristic polynomial of the `R`-linear endomorphism `f.restrictScalars R` is the polynomial
norm of the characteristic polynomial of the `S`-linear endomorphism `f`. -/
@[stacks 0BII "generalization"]
theorem LinearMap.charpoly_restrictScalars_of_tower (R : Type*) {S A : Type*}
    [CommRing R] [CommRing S] [AddCommGroup A]
    [Algebra R S] [Module S A] [Module R A] [IsScalarTower R S A]
    [Module.Free R S] [Module.Free S A] [Module.Finite S A]
    [Module.Free R A] [Module.Finite R A]
    (f : A →ₗ[S] A) : (f.restrictScalars R).charpoly = f.charpoly.norm R S := by
  by_cases hRS : Module.Finite R S
  swap
  · have : Subsingleton A := by
      by_contra hA
      rw [not_subsingleton_iff_nontrivial] at hA
      exact hRS (Module.Finite.of_free_tower_of_nontrivial R S A)
    have : Nontrivial S := by
      by_contra hS
      rw [not_nontrivial_iff_subsingleton] at hS
      exact hRS inferInstance
    nontriviality R
    have : IsEmpty (Free.ChooseBasisIndex S A) :=
      ⟨fun i ↦ (Free.chooseBasis S A).ne_zero i (Subsingleton.elim _ _)⟩
    have : IsEmpty (Free.ChooseBasisIndex R A) :=
      ⟨fun i ↦ (Free.chooseBasis R A).ne_zero i (Subsingleton.elim _ _)⟩
    simp [LinearMap.charpoly, Matrix.charpoly_isEmpty]
  have b := Module.finBasis' R S; generalize natfreerank R S = m at b ⊢
  have c := Module.finBasis' S A; generalize natfreerank S A = n at c ⊢
  simp_rw [← LinearMap.charpoly_toMatrix _ (b.smulTower c), ← LinearMap.charpoly_toMatrix _ c,
    norm_of_basis b, Matrix.charpoly, det_det_of_ringHomClass]
  rw [← det_reindex_self (Equiv.prodComm (Fin n) (Fin m))]
  congr 1; ext ij kl : 1; obtain ⟨i, j⟩ := ij; obtain ⟨k, l⟩ := kl
  simp only [charmatrix, scalar_apply, RingHom.mapMatrix_apply, Matrix.sub_apply, diagonal_apply,
    Prod.mk.injEq, map_apply, LinearMap.toMatrix_apply, Basis.smulTower_apply,
    LinearMap.coe_restrictScalars, map_smul, Basis.smulTower_repr, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, AlgHom.coe_polyToMatrix, reindex_apply, Equiv.prodComm_symm, Equiv.coe_prodComm,
    submatrix_apply, Prod.swap_prod_mk, Matrix.comp_apply, map_sub, apply_ite, RingHom.polyToMatrix_X,
    map_zero, RingHom.polyToMatrix_C, RingHom.coe_coe, leftMulMatrix_apply, coe_lmul_eq_mul,
    Matrix.ite_apply, Matrix.smul_apply, Matrix.one_apply, mul_comm, one_mul, zero_mul, Matrix.zero_apply,
    ← ite_and, LinearMap.mul_apply_apply, sub_left_inj, ite_eq_left_iff, not_and, ite_eq_right_iff,
    and_imp]
  grind

/-- **Stacks 0BIJ** (generalization).
Specialization of `charpoly_restrictScalars_of_tower` to left-multiplication: in a tower
`R ⊆ S ⊆ A`, the characteristic polynomial of `mul R A x` equals the polynomial norm over `R[X]`
of the characteristic polynomial of `mul S A x`. -/
@[stacks 0BIJ "generalization"]
theorem Algebra.charpoly_mul_of_tower (R S : Type*) {A : Type*}
    [CommRing R] [CommRing S] [Ring A]
    [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
    [Module.Free R S] [Module.Free S A] [Module.Finite S A]
    [Module.Free R A] [Module.Finite R A]
    (x : A) : (mul R A x).charpoly = (mul S A x).charpoly.norm R S :=
  LinearMap.charpoly_restrictScalars_of_tower R (mul S A x)

/-- In a tower `R ⊆ S ⊆ A` of finite free extensions, the characteristic polynomial of
left-multiplication by `algebraMap S A x` on `A` (as an `R`-module) is the characteristic
polynomial of left-multiplication by `x` on `S` raised to the `[A : S]`-th power. -/
theorem Algebra.charpoly_mul_algebraMap_of_tower (R A : Type*) {S : Type*}
    [CommRing R] [CommRing S] [Ring A]
    [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
    [Module.Free R S] [Module.Finite R S] [Module.Free S A]
    [Module.Free R A] [Module.Finite R A] (x : S) :
    (mul R A (algebraMap S A x)).charpoly = (mul R S x).charpoly ^ Module.finrank S A := by
  have := Module.Finite.of_restrictScalars_finite R S A
  rw [charpoly_mul_of_tower R S, ← coe_lmul_eq_mul, AlgHom.commutes, algebraMap_end_eq_smul_id]
  simp

/-- Conjugation of `mul R A x` by an `R`-algebra equivalence `e : A ≃ₐ[R] B` gives
`mul R B (e x)`. -/
theorem Algebra.conj_mul
    {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
    (e : A ≃ₐ[R] B) (x : A) :
    e.toLinearEquiv.conj (mul R A x) = mul R B (e x) := by
  ext; simp

/-- On the simple `R`-algebra `R[x] = R⟨{x}⟩`, the characteristic polynomial of multiplication
by `x` equals the minimal polynomial of `x`. -/
theorem Algebra.charpoly_mul_adjoin_eq_minpoly
    (R : Type*) [CommRing R] {S : Type*} [Ring S] [Algebra R S] (x : S)
    [Free R R[x]] [Module.Finite R R[x]] :
    (mul R R[x] ⟨x, by simp⟩).charpoly = minpoly R x := by
  let y : R[x] := ⟨x, by simp⟩
  let e : (R[X] ⧸ RingHom.ker (aeval (R := R) x)) ≃ₐ[R] R[x] :=
    (Ideal.quotientKerEquivRange _).trans <| Subalgebra.equivOfEq _ _
      (adjoin_singleton_eq_range_aeval _ _).symm
  have := Free.of_equiv e.symm.toLinearEquiv
  have := Module.Finite.equiv e.symm.toLinearEquiv
  have hex : e (X : R[X]) = y := by simp [e, y]
  have hey : e.symm y = (X : R[X]) := by rw [e.symm_apply_eq, hex]
  rw [← e.symm.toLinearEquiv.charpoly_conj, Algebra.conj_mul, hey,
    ← minpoly_eq_of_free_quotient, ← minpoly.algEquiv_eq e, hex,
    ← minpoly.algHom_eq (Subalgebra.val _) Subtype.val_injective]
  rfl

/-- **Stacks 0BIG**.
For a finite free extension `R ⊆ S` and `x ∈ S` such that `R[x]` is free over `R` and `S` is
free over `R[x]`, the characteristic polynomial of `Algebra.lmul R S x` equals
`(minpoly R x) ^ [S : R[x]]`. -/
@[stacks 0BIG]
theorem Algebra.charpoly_mul_eq_minpoly_pow (R : Type*) {S : Type*}
    [CommRing R] [Ring S] [Algebra R S] [Free R S] [Module.Finite R S]
    (x : S) [Free R R[x]] [Free R[x] S] :
    (mul R S x).charpoly = minpoly R x ^ Module.finrank R[x] S := by
  have := Finite.of_restrictScalars_finite R R[x] S
  have := finite_adjoin_simple_of_isIntegral (IsIntegral.isIntegral (R := R) x)
  let y : R[x] := ⟨x, by simp⟩
  have hx : mul R S x = (y • 1 : S →ₗ[R[x]] S).restrictScalars R := rfl
  rw [hx, LinearMap.charpoly_restrictScalars_of_tower, LinearMap.charpoly_smul_one, map_pow, norm_X_sub_C,
    charpoly_mul_adjoin_eq_minpoly]

/-- For a finite free `R`-algebra `S` and `x : S`, `norm R x` equals
`(-1) ^ [S : R]` times the constant coefficient of the characteristic polynomial of
left-multiplication by `x`. -/
theorem Algebra.norm_eq_neg_one_pow_finrank_mul_constantCoeff_charpoly (R : Type*) {S : Type*}
    [CommRing R] [Ring S] [Algebra R S] [Free R S] [Module.Finite R S] (x : S) :
    norm R x = (-1) ^ finrank R S * (mul R S x).charpoly.constantCoeff := by
  nontriviality R
  let b := Module.finBasis R S
  rw [norm_eq_matrix_det b, det_eq_sign_charpoly_coeff,
    charpoly_leftMulMatrix_eq_charpoly_mul, constantCoeff_apply, Fintype.card_fin]

/-- **Stacks 0BIH**.
For a finite extension `R ⊆ S` and `x ∈ S` such that `R[x]` is free over `R` and `S` is
free over `R[x]` (so that `S` is free over `R`), `norm R x` equals `(-1) ^ [S : R]` times the
constant coefficient of `minpoly R x` raised to the `[S : R[x]]`-th power. -/
@[stacks 0BIH]
theorem Algebra.norm_eq_neg_one_pow_finrank_mul_constantCoeff_minpoly_pow_finrank (R : Type*) {S : Type*}
    [CommRing R] [Ring S] [Algebra R S] [Module.Finite R S]
    (x : S) [Free R R[x]] [Free R[x] S] :
    norm R x = (-1) ^ finrank R S * (minpoly R x).constantCoeff ^ finrank R[x] S := by
  have := Module.Free.trans (R := R) (S := R[x]) (M := S)
  rw [norm_eq_neg_one_pow_finrank_mul_constantCoeff_charpoly, charpoly_mul_eq_minpoly_pow, map_pow]
