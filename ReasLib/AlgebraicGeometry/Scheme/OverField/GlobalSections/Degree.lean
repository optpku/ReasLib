/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.OverField.ClosedPoints
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.FiniteType

/-!
# Degrees of global-sections fields

This module relates the degree of the global-sections field of a proper, reduced, connected
scheme over a field to curve degrees, closed-point residue degrees, and degrees of
zero-dimensional closed subschemes.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField.GlobalSections

variable {k : Type u} [Field k]

/-- The degree over the base field of the global-sections algebra of a scheme over that field. -/
noncomputable abbrev finrank (X : SchemeOverField k) : ℕ :=
  Module.finrank k (Scheme.Hom.globalSectionsAlg X.hom)

end AlgebraicGeometry.SchemeOverField.GlobalSections

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

end AlgebraicGeometry.SchemeOverField
