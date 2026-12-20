/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Split/Basic.lean
  StacksCore/Algebra/Split/CentralSimple.lean
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Opposite
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import ReasLib.Algebra.CentralSimple.Basic
public import ReasLib.RingTheory.MatrixAlgebra.BaseChange
import Mathlib.RingTheory.SimpleRing.Matrix
import ReasLib.Tactic.StacksAttribute

/-! # Splitting fields and descent of finite central simplicity -/

@[expose] public section

universe u v w w'

open scoped TensorProduct

namespace Algebra

variable (K : Type u) (A : Type v) (L : Type w)
variable [Field K] [Ring A] [Algebra K A] [Field L] [Algebra K L]

/-- A field extension `L` of `K` *splits* a `K`-algebra `A` if `L ⊗[K] A` is isomorphic
to a (nontrivial) matrix algebra over `L`. -/
@[stacks 074Y]
def IsSplit (L : Type w) [CommRing L] [Algebra K L] : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ Nonempty (L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L)

variable {K A L}

theorem IsSplit.of_algEquiv (L : Type w) [CommRing L] [Algebra K L]
    {B : Type*} [Ring B] [Algebra K B]
    (h : IsSplit K A L) (e : A ≃ₐ[K] B) : IsSplit K B L := by
  obtain ⟨n, hn, ⟨iso⟩⟩ := h
  exact ⟨n, hn, ⟨(TensorProduct.congr AlgEquiv.refl e.symm).trans iso⟩⟩

/-- Splitting fields are upward closed: if `L` splits `A` then so does any
extension `L'` of `L`. -/
theorem IsSplit.of_isScalarTower {L : Type w} [CommRing L] [Algebra K L] (L' : Type w')
    [CommRing L'] [Algebra K L'] [Algebra L L'] [IsScalarTower K L L']
    (h : IsSplit K A L) : IsSplit K A L' := by
  obtain ⟨n, hn, ⟨iso⟩⟩ := h
  refine ⟨n, hn, ⟨?_⟩⟩
  exact (Algebra.TensorProduct.congr (Algebra.TensorProduct.rid L L' L').symm AlgEquiv.refl).trans
    <| (Algebra.TensorProduct.assoc K L L' L' L A).trans
    <| (Algebra.TensorProduct.congr AlgEquiv.refl iso).trans
    <| (matrixEquivTensorL L L' (Fin n) L').symm

/-- Splitting is invariant under isomorphism of the splitting field, across universes:
transport the `L`-algebra structure of `L'` along `e` and ascend the (trivial) tower. -/
lemma IsSplit.of_algEquiv_right (L : Type w) (L' : Type w') [CommRing L] [CommRing L'] [Algebra K L]
    [Algebra K L'] (h : IsSplit K A L) (e : L ≃ₐ[K] L') : IsSplit K A L' := by
  let : Algebra L L' := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower K L L' := .of_algebraMap_eq fun c ↦ (e.commutes c).symm
  exact h.of_isScalarTower L'

/-- Any algebraically closed extension splits a finite-dimensional central simple algebra. -/
theorem IsSplit.of_isAlgClosed [IsAlgClosed L] [IsSimpleRing A] [Algebra.IsCentral K A]
    [FiniteDimensional K A] : IsSplit K A L := by
  obtain ⟨n, hn, ⟨iso⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed (F := L) (R := L ⊗[K] A)
  exact ⟨n, hn.out, ⟨iso⟩⟩

/-- Splitting passes to the opposite algebra by transposing the matrix presentation. -/
theorem IsSplit.op {L : Type w} [CommRing L] [Algebra K L]
    (h : IsSplit K A L) : IsSplit K Aᵐᵒᵖ L := by
  obtain ⟨n, hn, ⟨e⟩⟩ := h
  refine ⟨n, hn, ⟨?_⟩⟩
  exact (TensorProduct.congr (AlgEquiv.toOpposite L L) AlgEquiv.refl).trans <|
    (TensorProduct.opAlgEquiv K L L A).trans <| e.op.trans <|
    AlgEquiv.mopMatrix.symm.trans (AlgEquiv.toOpposite L L).symm.mapMatrix

end Algebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- A matrix presentation after scalar extension detects finite central simplicity. -/
theorem Algebra.IsSplit.finite_central_simple (L : Type*) [Field L] [Algebra k L]
    (h : Algebra.IsSplit k A L) :
    Module.Finite k A ∧ Algebra.IsCentral k A ∧ IsSimpleRing A := by
  obtain ⟨n, hn, ⟨e⟩⟩ := h
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
  have hsimp : IsSimpleRing (L ⊗[k] A) :=
    .of_ringEquiv e.symm.toRingEquiv (IsSimpleRing.matrix (Fin n) L)
  -- `Algebra.IsCentral.of_algEquiv` is universe-monomorphic (`D D' : Type v`), so it cannot
  -- carry centrality from `Matrix (Fin n) (Fin n) L` to `L ⊗[k] A`; transport by hand.
  have hcent : Algebra.IsCentral L (L ⊗[k] A) := by
    have hM : Algebra.IsCentral L (Matrix (Fin n) (Fin n) L) := Algebra.IsCentral.matrix L L (Fin n)
    exact ⟨fun {x} hx => by
      obtain ⟨c, hc⟩ := hM.out ((MulEquivClass.apply_mem_center_iff e).mpr hx)
      exact ⟨c, by simpa using congr(e.symm $hc)⟩⟩
  have hfin : Module.Finite L (L ⊗[k] A) := Module.Finite.equiv e.symm.toLinearEquiv
  refine ⟨?_, Algebra.IsCentral.of_baseChange L, IsSimpleRing.right_of_tensor k L A⟩
  -- Compare cardinal ranks to distinguish zero from infinite dimension.
  rw [← Module.rank_lt_aleph0_iff]
  have hr := Module.rank_baseChange (R := L) (S := k) (M' := A)
  have h2 : Module.rank L (L ⊗[k] A) < Cardinal.aleph0 := Module.rank_lt_aleph0_iff.2 hfin
  rw [hr] at h2
  simpa using h2
