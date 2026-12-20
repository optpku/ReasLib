/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Module.ULift

/-! # Universe lifting for cotangent complexes of ring sheaves -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open HomologicalComplex ComplexShape
open SheafOfModules.RingedSite
open scoped Simplicial

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.CotangentComplex.UniverseLift

/-- The topology transported to the enlarged presentation of a site. -/
abbrev siteTopology.{s, o, h} {C : Type o} [Category.{h} C] (J : GrothendieckTopology C) :
    GrothendieckTopology (AsSmall.{s + 1} C) :=
  (AsSmall.down.{h, o, s + 1}).inducedTopology J

variable {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)

/-- The enlargement forgetful functor is an equivalence. -/
instance down_isEquivalence : (AsSmall.down.{u, u, u + 1} (C := C)).IsEquivalence :=
  inferInstanceAs ((AsSmall.equiv.{u, u, u + 1} (C := C)).inverse.IsEquivalence)

/-- The induced topology makes the enlargement a dense site presentation. -/
instance down_isDenseSubsite :
    (AsSmall.equiv.{u, u, u + 1} (C := C)).inverse.IsDenseSubsite (siteTopology.{u, u, u} J) J := by
  change (AsSmall.down.{u, u, u + 1}).IsDenseSubsite
    ((AsSmall.down.{u, u, u + 1}).inducedTopology J) J
  infer_instance

end SheafOfModules.RingedSite.CotangentComplex.UniverseLift
