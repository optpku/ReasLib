/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Graded
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Clifford
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.RiemannRoch
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Dimension
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme Scheme.Hom Scheme.Modules
open Scheme.DerivedQCoh
open ProperDualizingComplex

universe u v w

/- Exercise 111.56.2 (Results) (1): Hilbert polynomials of graded modules. -/

/- Exercise 111.56.2 (Results) (2): the Krull dimension of a Noetherian local ring `R`
equals the Krull dimension of the associated graded ring `⨁ n, m^n / m^{n+1}` of its
maximal ideal. -/

/- Exercise 111.56.2 (Results) (3): Riemann–Roch. -/

/- Exercise 111.56.2 (Results) (4): Clifford's theorem for a special invertible module
on a smooth projective geometrically irreducible curve: twice the zeroth cohomology
finrank is at most the degree plus two. -/

/- Exercise 111.56.2 (Results) (5): Chevalley's theorem. -/
@[stacks 09TX] #check
  (AlgebraicGeometry.Scheme.Hom.chevalley :
    ∀ {X Y : Scheme.{u}} (f : X ⟶ Y)
      [LocallyOfFinitePresentation f] [QuasiCompact f] {s : Set X},
      Topology.IsLocallyConstructible s → Topology.IsLocallyConstructible (f '' s))
