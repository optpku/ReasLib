/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Correspondence.Transpose.Graph
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Spectral.ConstructibleTopology
import ReasLib.AlgebraicGeometry.Scheme.Topology.Valuation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Stalk
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.MeromorphicFunction.Pullback
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Sections
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Localization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Dominant.Integral
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Topology.MinimalSpecialization
import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection
import ReasLib.RingTheory.Localization.TotalQuotient
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.GenericPoints
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.PullbackStalk
public import ReasLib.RingTheory.LocalRing.TameSymbol.Determinant
import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection.Denominator
public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay
public import ReasLib.RingTheory.LocalProperty
public import ReasLib.RingTheory.Catenary.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalSections.Degree
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Coordinate
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Over
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Properties
public import Mathlib.Algebra.Ring.MinimalAxioms

/-!
# The product of the projective line with itself

This module names the self-product of the projective line over a field `k`,
the space on which its self-correspondences are defined. A rational point
`x` defines a constant endomorphism by composing the projection to
`Spec k` with the point `x`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence.ProjectiveLine

variable {k : Type u} [Field k]

/-- The self-product `ℙ¹_k ×ₖ ℙ¹_k`. -/
abbrev Product (k : Type u) [Field k] : SchemeOverField k :=
  ProjectiveSpace.schemeOver k 1 ⨯ ProjectiveSpace.schemeOver k 1

/-- The constant endomorphism of `ℙ¹_k` with value the rational point `x`. -/
def constant
    (x : SchemeOverField.point k ⟶ ProjectiveSpace.schemeOver k 1) :
    ProjectiveSpace.schemeOver k 1 ⟶ ProjectiveSpace.schemeOver k 1 :=
  terminal.from (ProjectiveSpace.schemeOver k 1) ≫ x

end AlgebraicGeometry.Correspondence.ProjectiveLine
