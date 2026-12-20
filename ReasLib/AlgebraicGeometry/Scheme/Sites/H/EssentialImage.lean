/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.TopologyComparison.AbsoluteDerived
public import ReasLib.CategoryTheory.Sites.Derived.Sections.MayerVietoris
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.Presentation
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import ReasLib.AlgebraicGeometry.Scheme.StrictTransform
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.Spec.IdealSubobject
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.TwoGenerator
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Underlying scheme squares for the h topology

In the h-topology setting, this module turns a commutative square of schemes
over a fixed base into a commutative square of schemes. It takes the
underlying scheme at each vertex and the underlying scheme morphism on each
edge. The commutativity relation descends under the forgetful functor.
-/

@[expose] public section

open CategoryTheory hiding Square
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open CategoryTheory.GrothendieckTopology
open CategoryTheory.GrothendieckTopology.Derived
open CategoryTheory.GrothendieckTopology.Derived.Sections.MayerVietoris

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.H

/-- The underlying scheme square associated to a square in `Over S`. -/
def toSchemeSquare {S : Scheme.{u}} (sq : Square (Over S)) :
    CategoryTheory.Square Scheme.{u} where
  X₁ := sq.E.left
  X₂ := sq.Y.left
  X₃ := sq.Z.left
  X₄ := sq.X.left
  f₁₂ := sq.toY.left
  f₁₃ := sq.toZ.left
  f₂₄ := sq.inY.left
  f₃₄ := sq.inZ.left
  fac := congrArg (fun f : sq.E ⟶ sq.X ↦ f.left) sq.comm

end AlgebraicGeometry.Scheme.H

end
