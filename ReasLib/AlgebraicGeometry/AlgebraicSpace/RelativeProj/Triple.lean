/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Multiplication
public import ReasLib.CategoryTheory.Monoidal.Invertible

/-! # Imports for relative Proj triples

This module brings together tensor powers of module sheaves on algebraic spaces,
multiplication of homogeneous pieces of graded algebra sheaves, and
tensor-invertible objects in monoidal categories. Tensor invertibility can be
expressed by the existence of a two-sided tensor inverse.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped TensorProduct
open AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Sheaf.InternalModule
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

namespace DegreePieces

end DegreePieces

namespace DegreeOneTriple

end DegreeOneTriple

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
