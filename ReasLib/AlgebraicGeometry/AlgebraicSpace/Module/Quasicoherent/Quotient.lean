/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subobject.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Abelian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage

/-!
# Quasi-coherent quotients of a module on an algebraic space

A quasi-coherent quotient of a quasi-coherent module `F` on an algebraic space is an
epimorphism `F ⟶ Q` with `Q` quasi-coherent. Quotients are identified when they have
the same kernel.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QCoh

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

namespace Quotient

end Quotient

end AlgebraicGeometry.AlgebraicSpace.QCoh

