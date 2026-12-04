/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FiberBetti
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FiberEulerCharacteristic

/-!
# Derived pullback and fiber Euler characteristics

This module re-exports the imports for fiber Betti numbers and Euler
characteristics. Together they expose derived pullback, residue fields,
and locally free models of perfect complexes for studying the alternating
sum of dimensions of derived fiber cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

end AlgebraicGeometry.Scheme.ModuleDerived
