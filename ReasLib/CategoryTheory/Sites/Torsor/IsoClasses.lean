/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.Torsor.Basic
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphism classes of site torsors

This leaf owns the quotient-level torsor API used by cohomological classification statements.
The torsor itself remains the data owner in `Torsor.Basic`; this file adds only the canonical
isomorphism-class quotient, cover-triviality predicate, and the additive-to-multiplicative sheaf
bridge.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe w v u uι

namespace CategoryTheory
namespace Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Torsor

variable {G : Sheaf J GrpCat.{w}}

/-- The type of isomorphism classes of `G`-torsors. -/
@[stacks 03AJ "isomorphism classes of torsors"]
abbrev IsoClasses (G : Sheaf J GrpCat.{w}) :=
  _root_.Quotient (Torsor.isomorphicSetoid G)

namespace IsoClasses

variable {ι : Type uι} (V : ι → C)

end IsoClasses
end Torsor

/-- The canonical equivalence witness for `AddCommGrpCat.toCommGrp` is available globally for
downstream sheaf-composition constructions. -/
instance toCommGrp_isEquivalence :
    AddCommGrpCat.toCommGrp.IsEquivalence :=
  commGroupAddCommGroupEquivalence.symm.isEquivalence_functor

variable [J.HasSheafCompose (forget AddCommGrpCat.{max u v})]

/-- The canonical multiplicative sheaf associated to an additive sheaf. -/
@[stacks 03AJ "additive-to-multiplicative sheaf bridge"]
abbrev toSheafOfGroups (H : Sheaf J AddCommGrpCat.{max u v}) :
    Sheaf J GrpCat.{max u v} :=
  ((sheafCompose J AddCommGrpCat.toCommGrp) ⋙
    sheafCompose J (forget₂ CommGrpCat GrpCat)).obj H

/-- Read a section of the multiplicative presentation of an additive sheaf in its original
additive carrier. -/
@[stacks 03AJ "additive-to-multiplicative section readout"]
def toSheafOfGroupsValue (H : Sheaf J AddCommGrpCat.{max u v}) {U : Cᵒᵖ}
    (g : (toSheafOfGroups H).1.obj U) : H.1.obj U :=
  g

end Sheaf
end CategoryTheory
