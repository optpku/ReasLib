/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.Transitivity
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Fibre-product cone of cotangent complexes of algebraic spaces

For morphisms `X ⟶ B` and `Y ⟶ B` of algebraic spaces over a scheme `S`, this module
owns the object `E` of `D(O_W)` obtained as the mapping cone of the sum of the two
first transitivity maps
`Lp^* L_{X/B} ⊕ Lq^* L_{Y/B} ⟶ L_{W/B}`
on `W = X ×_B Y`, together with the comparison maps filling the fibre-product diagram.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open CochainComplex
open HomologicalComplex
open ComplexShape
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Cotangent

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Cotangent.FibreProduct

variable {S : Scheme.{u}}
variable {B X Y : AlgebraicSpace S}

/-- The structure morphism `X ×_B Y ⟶ B` of a fibre product of algebraic spaces. -/
abbrev toBase (f : X ⟶ B) (g : Y ⟶ B) : pullback f g ⟶ B :=
  pullback.fst f g ≫ f

end AlgebraicGeometry.AlgebraicSpace.Cotangent.FibreProduct
