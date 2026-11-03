/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.AffineComparison.Derived
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.BaseChange.Homology
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.FlatBaseChange
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Low-degree homology of naive cotangent base change

For a cartesian square of schemes, the canonical base-change map on naive cotangent complexes
is invertible on degree-zero homology and epic on degree-minus-one homology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace NaiveCotangent.BaseChange

variable {X X' Y Y' : _root_.AlgebraicGeometry.Scheme.{u}}
variable {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

end NaiveCotangent.BaseChange
end AlgebraicGeometry.Scheme.Hom
