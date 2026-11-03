/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.ProjectionFormula.Cohomology
import StacksCheckRecall

/-! # Functorial cohomology isomorphisms compatible with connecting maps -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived
open AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory.DerivedCategory ComplexShape TopologicalSpace

universe u

/- Lemma 75.23.1: for a perfect derived module and a bounded coherent relatively flat
complex with proper support, the canonical tensor cohomology comparison is an isomorphism. -/

/- Lemma 75.23.1: the comparison is functorial in the quasi-coherent module. -/

/- Lemma 75.23.1: the isomorphisms commute with the canonical connecting maps
of a short exact sequence of quasi-coherent modules. -/

