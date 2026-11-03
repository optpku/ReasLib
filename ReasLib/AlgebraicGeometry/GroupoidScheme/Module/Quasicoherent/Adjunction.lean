/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Cartesian
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Adjunctions for quasi-coherent modules on groupoid schemes

This module records conditions under which pullback of equivariant quasi-coherent modules along a
morphism of groupoid schemes is a left adjoint.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.GroupoidScheme.QCoh

variable {S : Scheme.{u}} {G H : GroupoidScheme S}

end AlgebraicGeometry.GroupoidScheme.QCoh
