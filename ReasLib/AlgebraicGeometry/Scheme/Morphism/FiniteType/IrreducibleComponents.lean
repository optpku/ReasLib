/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Irreducible
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.FiberClosure
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.NowhereDenseFiber
import Mathlib.Tactic.CrossRefAttribute

/-!
# Irreducible components of fibres of finite-type morphisms

This file relates the numbers of irreducible components of fibres over nonempty open subsets of
the target.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.FiniteType

end AlgebraicGeometry.Scheme.Hom.FiniteType
