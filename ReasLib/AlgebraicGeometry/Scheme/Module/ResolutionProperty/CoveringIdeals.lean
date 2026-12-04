/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sets.OpenCover
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.ResolutionProperty

/-!
# Covering ideals and the resolution property

This module brings together open covers, ideal subobjects of the structure sheaf, and
the finite-type condition for ideal sheaves given by finite generation on affine opens.
It also exports the resolution property, which asks that every finite-type quasi-coherent
module be a quotient of a finite locally free module.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
