/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections.Affine

/-!
# Derived global sections over an affine base

Derived global sections followed by restriction of scalars along the structure map
take derived modules on an algebraic space over `A` to `D(A)`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {A : Type u} [CommRing A]
variable {X : AlgebraicSpace (Spec (CommRingCat.of A))}

end AlgebraicGeometry.AlgebraicSpace.Modules
