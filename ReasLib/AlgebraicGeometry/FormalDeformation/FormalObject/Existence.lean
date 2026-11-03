/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.FiberIsoClass
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.Tensor
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Versal
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.MinimalVersal
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Schlessinger
public import ReasLib.Algebra.Algebra.ResidueImage
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Existence of versal and minimal versal formal objects

A predeformation category satisfying Schlessinger's first two conditions and
having finite-dimensional tangent space admits a versal formal object.
It also admits a minimal versal formal object with orbit-bijective differential.
Existence of a minimal versal formal object with bijective differential implies
these Schlessinger and finiteness conditions. Under separability of the residue
field over the residue image, bijectivity and orbit bijectivity coincide.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type (u + 1)} [Category.{u + 1} F]

namespace CategoryTheory.Functor

end CategoryTheory.Functor

namespace FormalObject

end FormalObject

namespace CategoryTheory.Functor

end CategoryTheory.Functor
