/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Final
public import ReasLib.Algebra.Category.Ring.KanExtension
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfSite
public import ReasLib.CategoryTheory.Sites.GlobalSections.ToposMorphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback on global-sections rings

This file constructs the canonical ring homomorphism
`GlobalSectionsRing Y ⟶ GlobalSectionsRing X` associated to a morphism `X ⟶ Y` of ringed
sites. Its underlying function is the structure-sheaf map on limits followed by native
initial reindexing along the opposite of the given representably flat base functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom

variable [UnivLE.{uX, w}] [UnivLE.{uY, w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [UnivLE.{max uY vX, w}]

end RingedSite.Hom

-- The function is assembled from canonical comparison maps.  Deferred obligations in this
-- declaration are confined to the ring-homomorphism laws and upstream naturality fields.
