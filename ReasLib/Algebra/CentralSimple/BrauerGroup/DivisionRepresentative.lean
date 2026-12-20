/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Split/Embedding.lean
-/

module

public import ReasLib.Algebra.CentralSimple.BrauerGroup.Group

/-! # Matrix and division algebra representatives of Brauer classes -/

@[expose] public section

universe u v

namespace BrauerGroup

variable {k : Type u} [Field k]

/-- A full matrix algebra over `A` represents the class of `A`. -/
@[simp]
theorem mk_matrix (A : Type v) [Ring A] [Algebra k A] [FiniteDimensional k A]
    [IsSimpleRing A] [Algebra.IsCentral k A] (ι : Type)
    [Nonempty ι] [Fintype ι] [DecidableEq ι] :
    mk k (Matrix ι ι A) = mk k A := by
  apply mk_eq_mk.mpr
  refine ⟨1, Fintype.card ι, one_ne_zero, Fintype.card_pos.ne', ⟨?_⟩⟩
  exact ((Matrix.reindexAlgEquiv k _ finOneEquiv).trans Matrix.uniqueAlgEquiv).trans
    (Matrix.reindexAlgEquiv k A (Fintype.equivFin ι))

/-- Every Brauer class admits a central division algebra representative. -/
theorem exists_divisionAlgebra (x : BrauerGroup.{u, v} k) :
    ∃ (D : Type v) (_ : DivisionRing D) (_ : Algebra k D) (_ : Module.Finite k D)
      (_ : Algebra.IsCentral k D), x = mk k D := by
  induction x using BrauerGroup.induction with | h A =>
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨n, _, D, _, _, _, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite k A
  have : Algebra.IsCentral k D := .of_matrix (Fin n) (h := .of_algEquiv k _ _ e)
  exact ⟨D, ‹_›, ‹_›, ‹_›, ‹_›, (mk_congr e).trans (mk_matrix D (Fin n))⟩

end BrauerGroup
