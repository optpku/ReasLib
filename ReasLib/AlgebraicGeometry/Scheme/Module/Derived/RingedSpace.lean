/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Nat.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace

/-!
# Scheme and ringed-space presentations of derived modules

This module re-exports the comparison between scheme module sheaves and
module sheaves on the underlying ringed space, along with the ringed-space
derived category and the derived-category interface for cochain complexes
indexed by the natural numbers.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules

namespace ModuleCech

end ModuleCech

end
