/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Opens.Instances
public import ReasLib.Topology.Sheaf.ExtensionByInitial.Basic
public import ReasLib.Topology.Sheaf.Pushforward
public import ReasLib.Topology.Sheaves.Pullback.Forget
public import ReasLib.Topology.Sheaves.Stalks.Pullback
public import ReasLib.Topology.Sheaf.Notation
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Lower-shriek constant sheaves

For an open subspace `U` of `X`, this module owns the functor sending `S` to the extension
`j![U, S]` and its universal description: morphisms from `j![U, S]` to a sheaf `F` are functions
from `S` to the sections `F(U)`.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open CategoryTheory.Limits
open TopCat.Opens.Subspace

noncomputable section

universe u

namespace TopCat.Sheaf.ExtensionByInitial.Constant

variable {X : TopCat.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) (Type u)]

/-- The comparison between sections of the categorical pullback to `U` over its top open and
sections of the original sheaf over `U`. -/
noncomputable def pullbackTopSectionIso
    (U : Opens X) (F : TopCat.Sheaf (Type u) X) :
    ((TopCat.Sheaf.pullback (Type u) (inclusion U)).obj F).presheaf.obj
        (op (⊤ : Opens (space U))) ≅
      F.presheaf.obj (op U) :=
  (((TopCat.Sheaf.forget (Type u) (space U)).mapIso
      ((U.isOpenEmbedding.sheafPullbackIso (Type u)).app F)).app
        (op (⊤ : Opens (space U)))) ≪≫
    F.presheaf.mapIso
      (eqToIso (congrArg op (Opens.isOpenEmbedding_obj_top U)))

end TopCat.Sheaf.ExtensionByInitial.Constant

namespace TopCat

/-- Notation for the lower-shriek constant sheaf `j![U, S]`. -/
scoped notation:max "j![" U ", " S "]" =>
  TopCat.Sheaf.ExtensionByInitial.Constant.obj U S

end TopCat

end

end
