/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.ProjectionFormula.Ext
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.InternalHom.ClosedPresentation
import StacksCheckRecall

/-! # Functorial Ext projection isomorphisms and their connecting maps -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived.ExtProjectionFormula
open AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory.DerivedCategory CategoryTheory.Limits ComplexShape TopologicalSpace

universe u

/- Lemma 75.23.2. For quasi-coherent coefficients, the canonical Ext projection
comparison is an isomorphism in every integer degree. -/

