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
# Formally smooth morphisms of algebraic spaces

A morphism of algebraic spaces is formally smooth when its induced transformation
of functors of points is formally smooth.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism of algebraic spaces is formally smooth when its induced transformation
of functors of points is formally smooth. -/
class FormallySmooth {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop where
  /-- The induced transformation of functors of points is formally smooth. -/
  ofFunctor : Scheme.Over.FormallySmooth f

namespace FormallySmooth

end FormallySmooth

end AlgebraicGeometry.AlgebraicSpace
