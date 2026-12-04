/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.ResolutionProperty

/-!
# Imports for relative ampleness and the resolution property

This module re-exports the relative ampleness imports for scheme
modules, including restriction to the preimage of an open of the base.
It also exports the resolution property, which asks that every
finite-type quasi-coherent module be a quotient of a finite locally
free module.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
