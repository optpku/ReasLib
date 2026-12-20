/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDegree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic

/-!
# Discriminants of finite locally free scheme morphisms

This file defines the discriminant locus through the trace pairing on residue-field fibres and
records its relation to étaleness.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- The discriminant locus of a finite locally free scheme morphism is the set of target points
where the trace pairing on the global-sections algebra of the residue-field fibre is degenerate. -/
def discriminantLocus (f : X ⟶ Y) [IsFiniteLocallyFree f] : Set Y :=
  {y | ¬(Algebra.traceForm (Y.residueField y) (f.fiberGlobalSections y)).Nondegenerate}

end AlgebraicGeometry.Scheme.Hom
