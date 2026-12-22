/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.Algebra.Category.Module.Internal.ChangeOfRings
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Global sections of sheaves of rings

The global sections ring is the limit of the underlying presheaf of rings.
Forgetting to types preserves this limit under the object-universe bound, even when the
site objects and morphisms lie in different universes. The equivalence
`RingedSite.ToposHom.ringSectionsEquiv` identifies its elements with families of
sections compatible with every restriction map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe uX vX uY vY w

namespace RingedSite.ToposHom

/-- Forgetting ring structure preserves a sheaf's limiting cone even when
the site-object and site-morphism universes are different. -/
noncomputable instance ringForgetPreservesLimit
    {C : Type uX} [Category.{vX} C] {J : GrothendieckTopology C}
    [UnivLE.{uX, w}] (R : Sheaf J RingCat.{w}) :
    PreservesLimit R.obj (forget RingCat.{w}) :=
  preservesLimit_of_preserves_limit_cone (RingCat.limitConeIsLimit R.obj)
    (Types.Small.limitConeIsLimit (R.obj ⋙ forget RingCat.{w}))

/-- The underlying elements of the ring limit are compatible sections of its
underlying type-valued presheaf. -/
noncomputable def ringSectionsEquiv
    {C : Type uX} [Category.{vX} C] {J : GrothendieckTopology C}
    [UnivLE.{uX, w}] (R : Sheaf J RingCat.{w}) :
    (limit R.obj : RingCat.{w}) ≃ (R.obj ⋙ forget RingCat.{w}).sections :=
  (preservesLimitIso (forget RingCat.{w}) R.obj).toEquiv.trans
    (Types.limitEquivSections (R.obj ⋙ forget RingCat.{w}))

variable [UnivLE.{uX, w}] [UnivLE.{uY, w}]

end RingedSite.ToposHom
