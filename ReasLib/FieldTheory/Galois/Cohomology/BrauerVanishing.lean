/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Galois.Cohomology.Units
public import ReasLib.Algebra.CentralSimple.BrauerGroup.Group
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Galois cohomology and the Brauer group

This module re-exports the discrete Galois module of units of a separable closure and the
commutative group structure on Brauer classes of central simple algebras. It also makes
available the basic theory of module torsion and the definitions for finite-dimensional
vector spaces.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Action.ModuleCat

namespace GaloisCohomology

end GaloisCohomology

end
