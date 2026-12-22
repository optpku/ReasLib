/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.Skyscraper
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import Mathlib.Topology.Sheaves.Skyscraper
public import ReasLib.Topology.Sheaves.Ring.Definition
public import ReasLib.Topology.Sheaves.Stalks.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of module pullbacks

This file owns the explicit stalk comparison for the inverse image of a sheaf of modules on a
topological space.  The comparison is built from the pullback--pushforward adjunction and the
stalk--skyscraper adjunction.  In particular, its inverse is data in this API rather than a map
selected from an `IsIso` proof.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
  TopCat TopologicalSpace Opposite

noncomputable section

universe u

namespace TopCat.Sheaf

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (𝒪 : Y.Sheaf CommRingCat.{u})

/-- The commutative-ring sheaf on `X` obtained by pulling back `𝒪` along `f`. -/
@[stacks 008H "inverse-image commutative-ring sheaf"]
noncomputable abbrev pullbackRing : X.Sheaf CommRingCat.{u} :=
  (TopCat.Sheaf.pullback CommRingCat f).obj 𝒪

/-- The ring homomorphism on stalks induced by the canonical pullback stalk isomorphism. -/
@[stacks 008H "pullback stalk ring map"]
noncomputable abbrev pullbackStalkRingMap (x : X) :
    𝒪.presheaf.stalk (f x) →+* (pullbackRing f 𝒪).presheaf.stalk x :=
  (TopCat.Sheaf.stalkPullbackIso f 𝒪 x).hom.hom

variable (x : X)

section Skyscraper

variable (N : ModuleCat ((pullbackRing f 𝒪).presheaf.stalk x))

end Skyscraper

section Comparison

variable (M : SheafOfModules 𝒪.ringSheafOfComm)

/-- The additive map on stalks induced by the unit of the module pullback--pushforward
adjunction. -/
@[stacks 05V5 "module pullback stalk unit"]
noncomputable def modulePullbackUnitAdd :
    TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.val.presheaf (f x) ⟶
      TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        ((SheafOfModules.pullback (commRingSheafPullbackUnit f 𝒪)).obj M).val.presheaf x :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
      ((SheafOfModules.toSheaf 𝒪.ringSheafOfComm).map
        ((SheafOfModules.pullbackPushforwardAdjunction
          (commRingSheafPullbackUnit f 𝒪)).unit.app M)).hom ≫
    TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f
      ((SheafOfModules.pullback (commRingSheafPullbackUnit f 𝒪)).obj M).val.presheaf x

end Comparison

end TopCat.Sheaf
