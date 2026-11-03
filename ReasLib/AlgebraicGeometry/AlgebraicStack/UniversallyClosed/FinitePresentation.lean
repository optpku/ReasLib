/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineSpace
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Closed
public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact

/-!
# Finite-presentation tests for universal closedness of algebraic stacks

Universal closedness of a quasi-compact morphism of algebraic stacks can be
tested on locally finitely presented affine base changes, or on all relative
affine spaces over a smooth surjective scheme atlas of the target.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Bicategory
open scoped Bicategory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Closed

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable   (f : X ⟶ Y)

namespace forallAffineLocallyOfFinitePresentation

end forallAffineLocallyOfFinitePresentation

namespace existsSmoothAffineSpace

end existsSmoothAffineSpace

end Closed

namespace UniversallyClosed

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable   (f : X ⟶ Y) 

end UniversallyClosed

end AlgebraicGeometry.AlgebraicStack
