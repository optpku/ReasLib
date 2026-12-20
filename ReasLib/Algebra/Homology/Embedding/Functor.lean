/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.Tactic.CrossRefAttribute

/-!
# Extension of complexes and change of coefficients

Extension by zero along an embedding of complex shapes commutes canonically with every functor
preserving zero morphisms.  The comparison is constructed degreewise: on the image of the
embedding it is the evident identity comparison, and off the image it is the unique isomorphism
between zero objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe vA vB uA uB

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
variable {A : Type uA} {B : Type uB}
variable [Category.{vA} A] [Category.{vB} B]
variable [HasZeroMorphisms A] [HasZeroMorphisms B]
variable [HasZeroObject A] [HasZeroObject B]
variable (e : c.Embedding c') (F : A ⥤ B) [F.PreservesZeroMorphisms]

/-- Extend an `A`-valued complex by zero and then apply `F` termwise. -/
abbrev mapSource :
    HomologicalComplex A c ⥤ HomologicalComplex B c' :=
  e.extendFunctor A ⋙ F.mapHomologicalComplex c'

/-- Apply `F` termwise and then extend the resulting `B`-valued complex by zero. -/
abbrev mapTarget :
    HomologicalComplex A c ⥤ HomologicalComplex B c' :=
  F.mapHomologicalComplex c ⋙ e.extendFunctor B

/-- The degreewise comparison between applying `F` after extension and extending after applying
`F`.  On degrees in the image of `e` it uses `extendXIso`; elsewhere it is the unique
isomorphism between zero objects. -/
noncomputable def mapComponentIso (K : HomologicalComplex A c) (i' : ι') :
    ((mapSource e F).obj K).X i' ≅ ((mapTarget e F).obj K).X i' :=
  open scoped Classical in
    if h : ∃ i, e.f i = i' then
      F.mapIso (K.extendXIso e h.choose_spec) ≪≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e h.choose_spec).symm
    else
      (F.map_isZero
        (K.isZero_extend_X e i' (fun i hi ↦ h ⟨i, hi⟩))).iso
          (((F.mapHomologicalComplex c).obj K).isZero_extend_X
            e i' (fun i hi ↦ h ⟨i, hi⟩))

end ComplexShape.Embedding
