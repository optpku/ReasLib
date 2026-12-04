/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Imports for determinants of naive cotangent complexes

This module brings together determinant lines of perfect complexes of Tor
amplitude `[-1, 0]` and the naive cotangent complex. It also re-exports
syntomic and quasi-finite morphisms and the construction of a compatible
global section from a value on the whole space.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Tate

end AlgebraicGeometry.Scheme.Hom.Tate
