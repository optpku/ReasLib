/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.IrreducibleComponent.Multiplicity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Noetherian

/-!
# Curve degree across irreducible components

This file records the decomposition of the degree of a finite locally free module on a proper
scheme of dimension at most one into contributions from its one-dimensional irreducible
components.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.curveDegree

variable {k : Type u} [Field k]
variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules.curveDegree
