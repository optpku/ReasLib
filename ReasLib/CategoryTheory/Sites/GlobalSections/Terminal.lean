/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Global sections through the terminal sheaf

This leaf identifies global sections of a type-valued sheaf with morphisms
from the canonical terminal sheaf.  It packages the terminal choice once, so
downstream arguments do not expose `PUnit` or repeat sheafification transport.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C]

/-- The constant sheaf on a singleton type is canonically isomorphic to the
terminal type-valued sheaf. -/
noncomputable def constantPUnitIsoTerminal
    (J : GrothendieckTopology C) [HasWeakSheafify J (Type w)] :
    (constantSheaf J (Type w)).obj PUnit.{w + 1} ≅
      Sheaf.terminal J Types.isTerminalPUnit := by
  simpa [constantSheaf, Sheaf.terminal] using
    (sheafificationIso (Sheaf.terminal J Types.isTerminalPUnit)).symm

/-- Global sections are canonically equivalent to morphisms from the chosen
terminal sheaf. -/
noncomputable def ΓObjEquivTerminalHom
    (J : GrothendieckTopology C) [HasWeakSheafify J (Type w)]
    [HasGlobalSectionsFunctor J (Type w)] (F : Sheaf J (Type w)) :
    (Sheaf.Γ J (Type w)).obj F ≃ (Sheaf.terminal J Types.isTerminalPUnit ⟶ F) :=
  (Sheaf.ΓObjEquivHom J F PUnit.{w + 1}).trans
    ((constantPUnitIsoTerminal J).homCongr (Iso.refl F))

end CategoryTheory.Sheaf
