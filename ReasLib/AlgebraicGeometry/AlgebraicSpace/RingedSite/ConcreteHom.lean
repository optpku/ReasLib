/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.LeftExact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction

/-!
# Étale ringed topoi of algebraic spaces

This module brings together the small étale ringed sites of algebraic spaces
and finite-limit preservation for the geometric inverse image on étale sheaves.
It also re-exports the pullback–pushforward adjunction for module sheaves on
ringed topoi, where pullback incorporates extension of scalars.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleRingedTopos
variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.EtaleRingedTopos
