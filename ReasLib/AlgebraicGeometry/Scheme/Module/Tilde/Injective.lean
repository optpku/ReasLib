/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Topology.NoetherianSpace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology

/-!
# Affine module sheaves, injectivity, and Noetherian spaces

This module re-exports the construction of the sheaf associated to a module on an affine
scheme and the theory of injective modules, including Baer's criterion. It also brings
together the theory of Noetherian topological spaces and the ringed-space module
cohomology API.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.tilde

end AlgebraicGeometry.tilde
