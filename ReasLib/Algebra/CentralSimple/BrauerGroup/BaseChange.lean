/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/BrauerGroup/BaseChange.lean
-/

module

public import ReasLib.Algebra.CentralSimple.BaseChange
public import ReasLib.Algebra.CentralSimple.BrauerGroup.Group
public import ReasLib.RingTheory.MatrixAlgebra.BaseChange

/-! # Extension of scalars for Brauer classes

The field extension and the algebra being extended may belong to independent universes.
The new representative is the tensor product of the two.
-/

@[expose] public section

noncomputable section

universe u v w z

open scoped TensorProduct
open Algebra.TensorProduct

variable (K : Type u) (L : Type w) [Field K] [Field L] [Algebra K L]

/-- Brauer equivalence survives scalar extension. -/
theorem IsBrauerEquivalent.baseChange {K : Type u} [Field K] (L : Type w)
    [Field L] [Algebra K L] {A B : CSA.{u, v} K} (h : IsBrauerEquivalent A B) :
    IsBrauerEquivalent (A.baseChange L) (B.baseChange L) := by
  obtain ⟨n, m, hn, hm, ⟨e⟩⟩ := h
  refine ⟨n, m, hn, hm, ⟨?_⟩⟩
  exact (matrixBaseChange K L (Fin n) A).trans <|
    (congr AlgEquiv.refl e).trans (matrixBaseChange K L (Fin m) B).symm

namespace BrauerGroup

variable [Small.{v} K]

/-- Extension of scalars along a field extension sends `[A]` to `[L ⊗[K] A]`. -/
def baseChange : BrauerGroup.{u, v} K →* BrauerGroup.{w, max w v} L where
  toFun := Quotient.map (fun A : CSA.{u, v} K ↦ A.baseChange L)
    fun _ _ h ↦ IsBrauerEquivalent.baseChange L h
  map_one' := by
    apply mk_congr (k := L) (A := L ⊗[K] Shrink.{v} K) (B := Shrink.{max w v} L)
    exact (congr AlgEquiv.refl (Shrink.algEquiv K K)).trans <|
      (Algebra.TensorProduct.rid K L L).trans (Shrink.algEquiv L L).symm
  map_mul' x y := by
    induction x using BrauerGroup.induction with | h A =>
    induction y using BrauerGroup.induction with | h B =>
    apply mk_congr (k := L) (A := L ⊗[K] (A ⊗[K] B)) (B := (L ⊗[K] A) ⊗[L] (L ⊗[K] B))
    exact ((Algebra.TensorProduct.assoc K K L L A B).symm.trans
      (congr (Algebra.TensorProduct.rid L L (L ⊗[K] A)).symm AlgEquiv.refl)).trans
        (Algebra.TensorProduct.assoc K L L (L ⊗[K] A) L B)

@[simp]
theorem baseChange_mk (A : Type v) [Ring A] [Algebra K A] [FiniteDimensional K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] :
    baseChange K L (mk K A) = mk L (L ⊗[K] A) := rfl

omit [Small.{v} K] in
@[simp]
theorem baseChange_self :
    baseChange.{u, max u v, u} K K = .id (BrauerGroup.{u, max u v} K) := by
  ext x
  induction x using BrauerGroup.induction with | h A =>
  exact mk_congr (Algebra.TensorProduct.lid K A)

theorem baseChange_comp (M : Type (max w z)) [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] :
    (baseChange L M).comp (baseChange K L) =
      baseChange.{u, v, max w z} K M := by
  ext x
  induction x using BrauerGroup.induction with | h A =>
  simp only [MonoidHom.comp_apply, baseChange_mk]
  exact mk_congr <| (Algebra.TensorProduct.assoc K L M M L A).symm.trans (congr (Algebra.TensorProduct.rid L M M) AlgEquiv.refl)

end BrauerGroup

end
