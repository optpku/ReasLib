/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Filtration.Complex.GradedPieceColumn

/-!
# Functorial homology of graded-piece columns

The objectwise homology comparison for a reindexed graded-piece column is natural in the
filtered complex.  This leaf packages those comparisons as a natural isomorphism, so later page
constructions can use functor composition instead of rebuilding componentwise naturality.
-/

@[expose] public section

open CategoryTheory.HomologicalComplex.Filtered
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.GradedPiece.Column

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C]
variable [CategoryWithHomology C]

/-- Homology of a fixed reindexed graded-piece column is naturally the corresponding graded-piece
homology in total degree `p + q`. -/
@[stacks 012M "functorial homology comparison for a graded-piece column"]
noncomputable def homologyNatIso (p q : ℤ) :
    functor (C := C) p ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) q ≅
      gradedPieceFunctor p ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (p + q) :=
  NatIso.ofComponents (fun K ↦ (homologyIso K p q))
    (fun f ↦ homologyIso_hom_naturality f p q)

@[simp]
lemma homologyNatIso_hom_app (K : FilteredComplex C) (p q : ℤ) :
    (homologyNatIso p q).hom.app K = (homologyIso K p q).hom := rfl

@[simp]
lemma homologyNatIso_inv_app (K : FilteredComplex C) (p q : ℤ) :
    (homologyNatIso p q).inv.app K = (homologyIso K p q).inv := rfl

end CategoryTheory.FilteredComplex.GradedPiece.Column
