/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.Sheafification.FreeAbelianYoneda.Weak
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian

/-!
# Sheafified free abelian Yoneda presheaves

This leaf treats the additive canonical-sections refinement of the sheafification of the free
abelian Yoneda presheaf. The weaker Hom/evaluation API is owned by `FreeAbelianYoneda.Weak`.
Both are distinct from freely abelianizing an already sheafified representable, which has
different hypotheses and is owned by `FreeAbelianRepresentable`.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology.FreeAbelianYoneda

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasSheafify J AddCommGrpCat.{v}]

/-- Morphisms from the sheafified free abelian representable at `U` identify additively with raw
sections over `U`. -/
@[stacks 03AB "additive free-then-sheafify evaluation"]
noncomputable def homAddEquiv
    (U : C) (F : Sheaf J AddCommGrpCat.{v}) :
    (obj J U ⟶ F) ≃+ F.obj.obj (op U) :=
  ((sheafificationAdjunction J AddCommGrpCat.{v}).homAddEquiv _ F).trans
    (CategoryTheory.FreeAbelianYoneda.homAddEquiv U F.1)

/-- Morphisms from the sheafified free abelian representable at `U` identify additively with
sections over `U`. -/
noncomputable def homSectionsEquiv
    (U : C) (F : Sheaf J AddCommGrpCat.{v}) :
    (obj J U ⟶ F) ≃+
      ((sheafSections J AddCommGrpCat.{v}).obj (op U)).obj F :=
  (homAddEquiv J U F).trans
    ((sheafSectionsNatIsoEvaluation
      (J := J) (A := AddCommGrpCat.{v}) (X := U)).app F).symm.addCommGroupIsoToAddEquiv

/-- Sections over `U` identify additively with morphisms from the sheafified free abelian
representable at `U`. -/
noncomputable abbrev sectionsHomEquiv
    (U : C) (F : Sheaf J AddCommGrpCat.{v}) :
    ((sheafSections J AddCommGrpCat.{v}).obj (op U)).obj F ≃+
      (obj J U ⟶ F) :=
  (homSectionsEquiv J U F).symm

end CategoryTheory.GrothendieckTopology.FreeAbelianYoneda
