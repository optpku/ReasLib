/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.GroupScheme

/-!
# Abelian schemes

Abelian schemes are flat proper group schemes of finite presentation with
geometrically integral fibres.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

/-- An abelian scheme is a flat proper group scheme of finite presentation
with geometrically integral structure morphism. -/
class AbelianScheme {S : Scheme.{u}} (G : GroupScheme S) : Prop where
  [isFlat : AlgebraicGeometry.Flat G.X.hom]
  [isProper : AlgebraicGeometry.IsProper G.X.hom]
  [locallyOfFinitePresentation : AlgebraicGeometry.LocallyOfFinitePresentation G.X.hom]
  [geometricallyIntegral : GeometricallyIntegral G.X.hom]

/-- A flat proper finite-presentation group scheme with geometrically integral
structure morphism is an abelian scheme. -/
instance instAbelianScheme {S : Scheme.{u}} (G : GroupScheme S)
    [AlgebraicGeometry.Flat G.X.hom] [AlgebraicGeometry.IsProper G.X.hom]
    [AlgebraicGeometry.LocallyOfFinitePresentation G.X.hom]
    [GeometricallyIntegral G.X.hom] : AbelianScheme G where

end AlgebraicGeometry.GroupScheme
