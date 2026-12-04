/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Transitivity
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom
public import ReasLib.RingTheory.Extension.Cotangent.JacobiZariski
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived tools for transitivity of the naive cotangent complex

This module collects transitivity for the naive cotangent complex, the derived category of
module sheaves on a ringed space, and the homology sequence of a distinguished triangle.
It also exports the presentation-level Jacobi–Zariski sequences and the tools for expressing
local complete intersection conditions on affine section-ring maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry.RingedSpace.NaiveCotangent

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.NaiveCotangent

end AlgebraicGeometry.Scheme.Hom.NaiveCotangent
