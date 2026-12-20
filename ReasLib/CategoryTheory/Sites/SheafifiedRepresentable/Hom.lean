/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable

/-!
# Morphisms from sheafified representables

This module owns the universe-polymorphic Yoneda-style equivalence between
morphisms out of a sheafified representable and sections, together with its
functoriality in the target sheaf and representing object.
-/

@[expose] public section

open CategoryTheory Opposite

universe w u v

namespace CategoryTheory.GrothendieckTopology

noncomputable section

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- Morphisms from the sheafified representable of `U` to `F` are equivalent to sections of
`F` over `U`. -/
abbrev uliftSheafifiedRepresentableHomEquiv
    [HasWeakSheafify J (Type (max w u v))]
    (F : Sheaf J (Type (max w u v))) (U : C) :
    (J.uliftSheafifiedRepresentable U ⟶ F) ≃ F.obj.obj (op U) :=
  (((sheafificationAdjunction J (Type (max w u v))).homEquiv
    (CategoryTheory.uliftYoneda.{max w u v}.obj U) F).trans
      CategoryTheory.uliftYonedaEquiv.{max w u v})

/-- In the ambient universe, morphisms from the sheafified representable of `U` to `F` are
equivalent to sections of `F` over `U`. -/
abbrev sheafifiedRepresentableHomEquiv
    [HasWeakSheafify J (Type (max u v))]
    (F : Sheaf J (Type (max u v))) (U : C) :
    (J.sheafifiedRepresentable U ⟶ F) ≃ F.obj.obj (op U) :=
  J.uliftSheafifiedRepresentableHomEquiv F U

end

end CategoryTheory.GrothendieckTopology
