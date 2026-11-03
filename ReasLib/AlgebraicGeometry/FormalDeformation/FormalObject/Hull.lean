/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.Algebra.Algebra.ResidueImage
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Differential
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Versal
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.FiberIsoClass
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.Tensor

/-!
# Hulls of formal objects

A hull is a versal formal object whose differential is bijective. Under the
classical or separable hypotheses, Schlessinger's conditions and a finite
dimensional tangent space give existence of a hull.
-/

@[expose] public section

open CategoryTheory Limits

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.Functor

end CategoryTheory.Functor

namespace FormalObject

variable {F : Type (u + 1)} [Category.{u + 1} F]

end FormalObject

namespace CompleteLocalAlgCat

end CompleteLocalAlgCat

namespace CategoryTheory.Functor

end CategoryTheory.Functor
