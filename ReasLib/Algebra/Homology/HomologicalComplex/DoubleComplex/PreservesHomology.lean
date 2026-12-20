/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.DoubleComplex.Functor
public import ReasLib.Algebra.Homology.HomologicalComplex.DoubleComplex.Row
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology

/-!
# Homology after applying a functor to a double complex

When a functor preserves homology in one direction of a double complex, the componentwise
comparisons assemble into an isomorphism of complexes in the other direction.  The two
orientations are kept in the parallel namespaces `Map.Row.Homology` and
`Map.Column.Homology`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v₁ v₂ u₁ u₂ w₁ w₂

namespace HomologicalComplex₂

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D] [Abelian C] [Abelian D]
variable {I₁ : Type w₁} {I₂ : Type w₂}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}

namespace Map.Row.Homology

/-- The component comparison between row homology after mapping and the mapped homology complex
of the original double complex. -/
noncomputable def componentIso
    (K : HomologicalComplex₂ C c₁ c₂) (F : C ⥤ D) [F.Additive]
    (i : I₁) [∀ q : I₂, F.PreservesLeftHomologyOf ((K.flip.X q).sc i)] (q : I₂) :
    ((((F.mapHomologicalComplex₂ c₁ c₂).obj K).flip.X q).homology i) ≅
      ((F.mapHomologicalComplex c₂).obj (K.homology i)).X q :=
  (K.flip.X q).mapHomologyIso F i ≪≫ F.mapIso (K.rowHomologyIso i q)

end Map.Row.Homology

namespace Map.Column.Homology

/-- The component comparison between column homology after mapping and the mapped homology
object of the original column. -/
noncomputable def componentIso
    (K : HomologicalComplex₂ C c₁ c₂) (F : C ⥤ D) [F.Additive]
    (q : I₂) [∀ p : I₁, F.PreservesLeftHomologyOf ((K.X p).sc q)] (p : I₁) :
    (((F.mapHomologicalComplex₂ c₁ c₂).obj K).X p).homology q ≅
      ((F.mapHomologicalComplex c₁).obj
        (((HomologicalComplex.homologyFunctor C c₂ q).mapHomologicalComplex c₁).obj K)).X p :=
  (K.X p).mapHomologyIso F q

end Map.Column.Homology

end HomologicalComplex₂
