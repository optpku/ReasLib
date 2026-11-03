/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.Topology.Sheaf.Cohomology.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Properties
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme.Genus
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ProjectiveLine
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open AlgebraicGeometry.Scheme.DerivedQCoh
open AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme
open scoped AlgebraicGeometry

universe u

/- Exercise 111.63.2 (Theorems) (1): on a Noetherian space of Krull dimension at most `d`,
abelian sheaf cohomology vanishes in degrees `p > d`. -/

/- Exercise 111.63.2 (Theorems) (2): the sheaf of relative differentials of a smooth morphism
is finite locally free. -/

/- Exercise 111.63.2 (Theorems) (3): the dualizing module of a smooth proper morphism of
relative dimension `d` is isomorphic to `Λ[d] Ω[f.toShHom]`. -/

/- Exercise 111.63.2 (Theorems) (4): a smooth proper genus 0 curve over an algebraically
closed field is isomorphic to `ProjectiveLine`. -/

/- Exercise 111.63.2 (Theorems) (5): the genus of a nonempty equidimensional plane curve with
no embedded points is `((F.totalDegree - 1) * (F.totalDegree - 2)) / 2`. -/

