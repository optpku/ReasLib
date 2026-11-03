/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder.Functorial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder.ConormalSequence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing

/-!
# Conormal-differentials transitivity for formally unramified morphisms

A commutative triangle of algebraic spaces with formally unramified morphisms
`Z ⟶ X` and `Z ⟶ Y` has a canonical right-exact sequence
`C_{Z/Y} ⟶ C_{Z/X} ⟶ i^* Ω_{X/Y} ⟶ 0`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder.Differentials.Transitivity

variable {S : Scheme.{u}}
variable {X Y Z ZX ZY : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder.Differentials.Transitivity
