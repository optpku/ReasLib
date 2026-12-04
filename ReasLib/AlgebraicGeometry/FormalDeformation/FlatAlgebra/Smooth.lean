/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.Tangent
public import ReasLib.RingTheory.Extension.Cotangent.ExtOne.Smooth

/-!
# Flat algebra deformations and smoothness

This module re-exports the tangent-space theory of flat algebra deformations over the dual
numbers. It also exposes the naive cotangent Ext¹ theory for square-zero extensions and the
basic theory of smooth algebras.
-/

@[expose] public section

open CategoryTheory Functor

noncomputable section

universe u

namespace FlatAlgebraCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

end FlatAlgebraCat
