/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.FormalFiber.PRing
public import ReasLib.RingTheory.FormalFiber.Serre
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Finiteness prerequisites for higher direct images

This module re-exports higher direct images of module sheaves, coherence and
support, and the construction of closed subschemes from point closures. It also
brings together the commutative algebra of depth, Krull dimension, universal
catenarity, and properties of formal fibers, including Serre's conditions.
-/

@[expose] public section

open scoped ENat

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
