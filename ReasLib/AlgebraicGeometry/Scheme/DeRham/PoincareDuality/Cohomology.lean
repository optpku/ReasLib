/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CupProduct
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Cohomology.AffineBase
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.Topology.KrullDimension.Equidimensional
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Imports for Poincaré duality in de Rham cohomology

This module collects the cup product and affine-base de Rham cohomology
interfaces for the study of duality over a field. It also reexports global
sections of differentials, equidimensionality, and perfect pairings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape TopologicalSpace
open DerivedCategory.DerivedTensor.Right.Monoidal Functor.RightDerived.Homotopy
open scoped AlgebraicGeometry MonoidalCategory TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.CohomologyTrace

variable {k : Type u} [Field k]

variable {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))

end AlgebraicGeometry.Scheme.DeRham.CohomologyTrace

namespace AlgebraicGeometry.Scheme.DeRham

variable {k : Type u} [Field k] (X : SchemeOverField k) (d : ℕ)
variable [Nonempty X.left] [Smooth X.hom] [IsProper X.hom]
variable [EquidimensionalSpace X.left]

end AlgebraicGeometry.Scheme.DeRham
