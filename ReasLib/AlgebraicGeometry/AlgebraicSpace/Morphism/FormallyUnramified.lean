/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.Scheme.Over.FormallyLifting

/-!
# Formally unramified morphisms of algebraic spaces

A morphism of algebraic spaces over a scheme is formally unramified when its
transformation of functors of points is formally unramified. This property is
stable under composition.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism of algebraic spaces is formally unramified if it is formally
unramified as a transformation of functors of points. -/
class FormallyUnramified {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop where
  /-- The morphism is formally unramified as a transformation of functors. -/
  ofFunctor : Scheme.Over.FormallyUnramified f

namespace FormallyUnramified

end FormallyUnramified

end AlgebraicGeometry.AlgebraicSpace
