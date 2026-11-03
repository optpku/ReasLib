/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Definition

/-!
# Pushforwards of structure sheaves as quasi-coherent algebras

This file bundles the pushforward of the structure sheaf along a quasi-compact,
quasi-separated morphism as a quasi-coherent algebra over the target.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open RingedSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme
