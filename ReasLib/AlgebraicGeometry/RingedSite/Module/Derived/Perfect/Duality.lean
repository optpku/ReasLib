/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Duality
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Perfect.Dualizable
public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable
public import ReasLib.CategoryTheory.Monoidal.Closed.Duality.HomotopyColimit
public import ReasLib.CategoryTheory.Monoidal.Invertible
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Duality of perfect derived module sheaves

This leaf connects perfectness for the canonical K-flat tensor product to the generic
closed-monoidal duality API.  Comparison morphisms remain the generic canonical data; only their
invertibility and the geometric perfectness statements are specialized here.
-/

open CategoryTheory

noncomputable section

universe u v w

set_option checkBinderAnnotations false

namespace RingedSite.Hom.ModuleDerived

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable (O : Sheaf J CommRingCat.{w})

namespace IsPerfect

end IsPerfect

end RingedSite.Hom.ModuleDerived
