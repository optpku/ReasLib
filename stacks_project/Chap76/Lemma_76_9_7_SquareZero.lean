/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.SquareZeroRealization

/-!
# Square-zero algebras on the small étale site of an algebraic space

The inverse-image comparisons, canonical kernel module, and realization conditions
are supplied by their shared mathematical owners.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Functor
open CategoryTheory.Sheaf.InternalCommRing
open CategoryTheory.Sheaf.InternalRing
open SheafOfModules.RingedSite
open AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension

universe u

