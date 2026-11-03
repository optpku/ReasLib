/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Support.Closed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeTheoreticSupport
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubset.Proper.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Proper support of modules

A module has proper support over a morphism if its support is contained in
a closed subspace proper over the target. For finite-type quasi-coherent
modules along locally-of-finite-type morphisms this is equivalent to properness
of the scheme-theoretic support.

Properness over the base of the closed support of a finite-type quasi-coherent
module is preserved by pullback in a cartesian square.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Modules
