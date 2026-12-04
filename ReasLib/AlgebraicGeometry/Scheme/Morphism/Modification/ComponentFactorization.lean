/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification
public import ReasLib.RingTheory.Normal.Local

/-!
# Modifications and irreducible components

This module re-exports proper birational morphisms between integral schemes
and the construction of the reduced closed subscheme associated to an
irreducible component. It also gathers scheme-theoretic fibres, Krull dimension,
and local ring normality.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.IsModification

end AlgebraicGeometry.IsModification
