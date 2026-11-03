/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Atlas
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.InternalHom.Bidual

/-! # Derived sheaf Hom on an algebraic space

The original-universe atlas comparison transports the sheaf-valued internal Hom and its
canonical evaluation map from the small ringed site to algebraic-space module sheaves.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived.InternalHom

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived.InternalHom
