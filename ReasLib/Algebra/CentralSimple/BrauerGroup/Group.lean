/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/BrauerGroup/Basic.lean
-/

module

public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.SimpleRing.Matrix
public import ReasLib.Algebra.CentralSimple.Azumaya
public import ReasLib.Algebra.CentralSimple.TensorProduct
import ReasLib.Tactic.StacksAttribute

/-! # The Brauer group of a field

Tensor product and passage to the opposite algebra act on representatives in
any universe. The unit requires a copy of the base field in that universe.
The hypothesis `Small.{v} k` is automatic when the universe of the algebras
contains that of the field.
-/

@[expose] public section

add_to_stacks 074K "part i" IsBrauerEquivalent

open scoped TensorProduct

universe u v w

section MatrixEquivalence

variable {R : Type*} [CommSemiring R]

/-- Two algebras are matrix equivalent if some positive-size matrix algebras
over them are isomorphic. This also applies to algebras without simplicity,
centrality or finiteness hypotheses. -/
def Algebra.MatrixEquivalent (R : Type*) [CommSemiring R] (A B : Type*)
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] : Prop :=
  ∃ n m : ℕ, n ≠ 0 ∧ m ≠ 0 ∧
    Nonempty (Matrix (Fin n) (Fin n) A ≃ₐ[R] Matrix (Fin m) (Fin m) B)

/-- Tensor product preserves matrix equivalence in both variables. -/
theorem Algebra.MatrixEquivalent.tensorProduct {A B C D : Type*}
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    [Semiring C] [Algebra R C] [Semiring D] [Algebra R D]
    (hAC : MatrixEquivalent R A C) (hBD : MatrixEquivalent R B D) :
    MatrixEquivalent R (A ⊗[R] B) (C ⊗[R] D) := by
  obtain ⟨n₁, m₁, hn₁, hm₁, ⟨e₁⟩⟩ := hAC
  obtain ⟨n₂, m₂, hn₂, hm₂, ⟨e₂⟩⟩ := hBD
  refine ⟨n₁ * n₂, m₁ * m₂, Nat.mul_ne_zero hn₁ hn₂, Nat.mul_ne_zero hm₁ hm₂, ⟨?_⟩⟩
  exact (Matrix.reindexAlgEquiv R _ (finProdFinEquiv (m := n₁) (n := n₂))).symm.trans <|
    (Matrix.kroneckerTMulAlgEquiv (m := Fin n₁) (n := Fin n₂) (R := R) (S := R)
      (A := A) (B := B)).symm.trans <|
    (Algebra.TensorProduct.congr e₁ e₂).trans <|
    (Matrix.kroneckerTMulAlgEquiv (m := Fin m₁) (n := Fin m₂) (R := R) (S := R)
      (A := C) (B := D)).trans <|
    Matrix.reindexAlgEquiv R _ (finProdFinEquiv (m := m₁) (n := m₂))

end MatrixEquivalence

/-- Centrality is preserved on moving an algebra to a smaller universe. -/
instance Algebra.IsCentral.shrink (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [Small.{v} A] [Algebra.IsCentral R A] : Algebra.IsCentral R (Shrink.{v} A) :=
  { out := fun x hx ↦ by
      let e : Shrink.{v} A ≃ₐ[R] A := Shrink.algEquiv R A
      have h : e x ∈ Subalgebra.center R A := (MulEquivClass.apply_mem_center_iff e).mpr hx
      obtain ⟨r, hr⟩ := (Algebra.IsCentral.mem_center_iff R).mp h
      exact ⟨r, e.injective ((e.commutes r).trans hr.symm)⟩ }

variable {k : Type u} {A B : Type v} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
  [Ring B] [Algebra k B] [FiniteDimensional k B]

/-- Left-right multiplication identifies the tensor product with the opposite algebra
with the full matrix algebra in the basis of the given size. -/
@[stacks 074I]
noncomputable def CSA.tensorProductOppositeEquivMatrix (n : ℕ) [IsSimpleRing A]
    [Algebra.IsCentral k A] (hn : Module.finrank k A = n) :
    A ⊗[k] Aᵐᵒᵖ ≃ₐ[k] Matrix (Fin n) (Fin n) k :=
  (CSA.mulLeftRightAlgEquiv (k := k) ⟨.of k A⟩).trans
    (algEquivMatrix (Module.finBasisOfFinrankEq k A hn))

variable (k A) in
/-- The class of a central simple `k`-algebra `A` in the Brauer group of `k`. -/
@[sga "4½ Arcata 3.1" "class [A]"]
def BrauerGroup.mk [IsSimpleRing A] [Algebra.IsCentral k A] : BrauerGroup k :=
  Quotient.mk _ ⟨(.of k A)⟩

namespace BrauerGroup

section

variable [IsSimpleRing A] [Algebra.IsCentral k A] [IsSimpleRing B] [Algebra.IsCentral k B]

theorem mk_eq_mk : mk k A = mk k B ↔ Algebra.MatrixEquivalent k A B :=
  Quotient.eq

theorem mk_congr (e : A ≃ₐ[k] B) : mk k A = mk k B :=
  mk_eq_mk.mpr ⟨1, 1, one_ne_zero, one_ne_zero, ⟨e.mapMatrix⟩⟩

end

@[elab_as_elim]
protected theorem induction (x : BrauerGroup k) (P : BrauerGroup k → Prop) (h : ∀ (A : Type v)
    [Ring A] [Algebra k A] [FiniteDimensional k A] [IsSimpleRing A]
    [Algebra.IsCentral k A], P (mk k A)) : P x := by
  refine Quotient.inductionOn x fun C => ?_
  exact h C

instance instMul : Mul (BrauerGroup.{u, v} k) where
  mul := Quotient.map₂ CSA.tensorProduct fun {_ _} h₁ {_ _} h₂ ↦
    Algebra.MatrixEquivalent.tensorProduct h₁ h₂

lemma mk_mul_mk (A B : Type v) [Ring A] [Algebra k A] [FiniteDimensional k A] [IsSimpleRing A]
    [Algebra.IsCentral k A] [Ring B] [Algebra k B] [FiniteDimensional k B] [IsSimpleRing B]
    [Algebra.IsCentral k B] :
    BrauerGroup.mk k A * BrauerGroup.mk k B = BrauerGroup.mk k (A ⊗[k] B) := rfl

instance instCommSemigroup : CommSemigroup (BrauerGroup.{u, v} k) where
  mul_assoc x y z := by
    induction x using BrauerGroup.induction with | h A =>
    induction y using BrauerGroup.induction with | h B =>
    induction z using BrauerGroup.induction with | h C =>
    exact mk_congr (Algebra.TensorProduct.assoc k k k A B C)
  mul_comm x y := by
    induction x using BrauerGroup.induction with | h A =>
    induction y using BrauerGroup.induction with | h B =>
    exact mk_congr (Algebra.TensorProduct.comm k A B)

instance instInv : Inv (BrauerGroup k) where
  inv := Quotient.lift (fun (A : CSA k) ↦ BrauerGroup.mk k Aᵐᵒᵖ) fun A B h ↦ by
    rw [mk_eq_mk]
    obtain ⟨n, m, hn, hm, ⟨e⟩⟩ := h
    refine ⟨n, m, hn, hm, ⟨?_⟩⟩
    exact AlgEquiv.mopMatrix.trans <| e.op.trans AlgEquiv.mopMatrix.symm

lemma mk_inv (A : Type v) [Ring A] [Algebra k A] [FiniteDimensional k A]
    [IsSimpleRing A] [Algebra.IsCentral k A] :
    (BrauerGroup.mk k A)⁻¹ = BrauerGroup.mk k Aᵐᵒᵖ := rfl

section Unit

variable [Small.{v} k]

noncomputable instance instOne : One (BrauerGroup.{u, v} k) :=
  ⟨mk k (Shrink.{v} k)⟩

/-- An algebra with a full matrix presentation represents the neutral class. -/
theorem mk_eq_one_of_equiv_matrix [IsSimpleRing A] [Algebra.IsCentral k A]
    {ι : Type w} [Nonempty ι] [Fintype ι] [DecidableEq ι]
    (e : A ≃ₐ[k] Matrix ι ι k) : mk k A = 1 := by
  apply (mk_eq_mk (B := Shrink.{v} k)).mpr
  refine ⟨1, Fintype.card ι, one_ne_zero, Fintype.card_pos.ne', ⟨?_⟩⟩
  exact ((Matrix.reindexAlgEquiv k A finOneEquiv).trans Matrix.uniqueAlgEquiv).trans <| e.trans <|
    (Matrix.reindexAlgEquiv k k (Fintype.equivFin ι)).trans (Shrink.algEquiv k k).symm.mapMatrix

/-- Tensor product gives an abelian group. The opposite algebra represents the inverse. -/
@[stacks 074L, sga "4½ Arcata 3.1" "abelian group structure"]
noncomputable instance instCommGroup : CommGroup (BrauerGroup.{u, v} k) := by
  have h (x : BrauerGroup.{u, v} k) : x * 1 = x := by
    induction x using BrauerGroup.induction with | h A =>
    apply mk_congr (A := A ⊗[k] Shrink.{v} k) (B := A)
    exact (Algebra.TensorProduct.congr AlgEquiv.refl (Shrink.algEquiv k k)).trans
      (Algebra.TensorProduct.rid k k A)
  exact {
    mul_one := h
    one_mul := fun x ↦ (mul_comm _ _).trans (h x)
    inv_mul_cancel := fun x ↦ by
      induction x using BrauerGroup.induction with | h A =>
      have : NeZero (Module.finrank k A) := ⟨Module.finrank_pos.ne'⟩
      rw [mul_comm, mk_inv, mk_mul_mk]
      exact mk_eq_one_of_equiv_matrix (CSA.tensorProductOppositeEquivMatrix _ rfl) }

end Unit

@[simp] theorem mk_self_eq_one : mk k k = 1 :=
  mk_congr (Shrink.algEquiv k k).symm

@[simp, sga "4½ Arcata 3.1" "neutral element"]
theorem mk_matrix_eq_one (ι : Type*) [Nonempty ι] [Fintype ι] [DecidableEq ι] :
    mk k (Matrix ι ι k) = 1 :=
  mk_eq_one_of_equiv_matrix AlgEquiv.refl

end BrauerGroup
