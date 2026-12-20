/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Presheaf
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Singleton

/-!
# Presheaf comparisons for singleton formal coproduct replacements

This module records the map between the presheaves represented by a formal coproduct and a chosen
singleton-coproduct replacement.  It depends only on the generic presheaf realization of formal
coproducts.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

namespace Limits
namespace FormalCoproduct

variable {C : Type u} [Category.{v} C]

/-- The presheaf map induced by the canonical map to a chosen singleton-coproduct replacement. -/
def coproductSingletonComparison (K L : FormalCoproduct.{w} C) [HasCoproduct K.obj]
    (hL : coproductSingleton K = L) :
    toPresheaf.obj K ⟶ toPresheaf.obj L :=
  toPresheaf.map (toCoproductSingletonOfEq K L hL)

end FormalCoproduct
end Limits

end CategoryTheory
