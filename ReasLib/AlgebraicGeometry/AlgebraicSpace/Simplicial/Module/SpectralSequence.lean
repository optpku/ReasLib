/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.Module.Cohomology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.FppfHypercovering
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Abutment
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Imports for cohomological spectral sequences of simplicial modules

This module brings together the module pullback and cohomology framework for
simplicial algebraic spaces and the fppf hypercovering condition. It also re-exports
the theory of abutments of first-quadrant cohomological spectral sequences, in which
the limiting page describes the associated graded pieces of a filtered target.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open Functor
open scoped Simplicial

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

end AlgebraicGeometry.AlgebraicSpace.Simplicial
