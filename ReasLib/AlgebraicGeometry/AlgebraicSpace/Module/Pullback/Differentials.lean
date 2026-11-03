/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Differentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage

/-!
# Pullback comparison for relative differentials of algebraic spaces

A commutative square of algebraic spaces makes the composite of `f^♯` with the pushed
universal derivation into a `Y`-derivation.  Universality of `Ω_{X/Y}` and the
pullback–pushforward adjunction of `ringedToposHom f` produce the canonical comparison
`c_f : f^* Ω_{X/Y} ⟶ Ω_{X'/Y'}`.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry ConcreteCategory
open AlgebraicGeometry.AlgebraicSpace
open PresheafOfModules.DifferentialsConstruction
open Sheaf.InternalModule

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Hom

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Differentials

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Hom.Differentials
