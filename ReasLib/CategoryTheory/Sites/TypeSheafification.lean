/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Plus
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.CategoryTheory.Limits.Types.Multiequalizer
public import Mathlib.CategoryTheory.UnivLE
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Presheaf.Basic

/-!
# Type-valued sheafification

This file owns the universe-stable local properties of the `Type`-valued
`Plus` construction and sheafification unit. The large-universe weak
equivalence bridge is kept separately in `Sites.LargeTypeSheafification`.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v w w'

noncomputable section

namespace CategoryTheory.GrothendieckTopology

namespace TypeSheafification

/-- The plus presheaf associated to a Type-valued presheaf on a site. -/
def plusObj
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (P : Cᵒᵖ ⥤ Type w) [UnivLE.{max u v, w}] : Cᵒᵖ ⥤ Type w := J.plusObj P

/-- The canonical morphism from a Type-valued presheaf to its plus presheaf. -/
def toPlus
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (P : Cᵒᵖ ⥤ Type w) [UnivLE.{max u v, w}] : P ⟶ plusObj J P := J.toPlus P

/-- The double plus presheaf associated to a Type-valued presheaf is a sheaf. -/
theorem isSheaf_plus_plus
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (P : Cᵒᵖ ⥤ Type w) [UnivLE.{max u v, w}] :
    Presheaf.IsSheaf J (J.plusObj (J.plusObj P)) := by
  exact Plus.isSheaf_plus_plus J P

end TypeSheafification

/-!
## Representations by matching families

The declarations in this namespace describe the concrete two-stage `Plus`
model of `J.sheafify F`.  They deliberately retain the site-sized `Type
(max u v)` codomain of the construction, rather than adding universe
assumptions to source-facing representation statements.
-/

namespace Sheafify

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable (F : Cᵒᵖ ⥤ Type (max u v))
variable (U : C)

end Sheafify

end CategoryTheory.GrothendieckTopology
