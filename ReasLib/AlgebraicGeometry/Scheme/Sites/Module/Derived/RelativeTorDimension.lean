/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.TorDimension.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CommRingedHom
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Derived.EtaleRestriction

/-! # Relative Tor dimension under small étale restriction -/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.AssociatedModule
open RingedSite.Hom RingedSite.Hom.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.SiteRestriction

variable {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.SiteRestriction
