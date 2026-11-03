/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.LowerShriek
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.ExtensionComparison
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel

/-! # Étale base change from chart limits and K-injective complexes -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite ComplexShape
open CategoryTheory.Sheaf.InternalModule RingedSite.ToposHom

noncomputable section

set_option backward.isDefEq.respectTransparency false
-- Public comparisons retain their private chart and cochain implementations.
set_option backward.privateInPublic true

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.EtaleBaseChangeModel

variable {S : Scheme.{u}} {X' X Y' Y : AlgebraicSpace S}
variable {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
variable [Etale g] [Etale h]

end AlgebraicGeometry.AlgebraicSpace.Modules.EtaleBaseChangeModel

