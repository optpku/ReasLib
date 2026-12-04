/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HomFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.AffineBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.ClosedImmersion

/-!
# Module Hom functors and closed immersions of algebraic spaces

This module reexports the Hom functor that assigns to a test scheme over the base
the maps between two modules on the base-changed space. It brings together the
affineness of closed immersions and the base-change comparison for pushforwards
of quasi-coherent modules along affine morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

end AlgebraicGeometry.AlgebraicSpace.Modules
