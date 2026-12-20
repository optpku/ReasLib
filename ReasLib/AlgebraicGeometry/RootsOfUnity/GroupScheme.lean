/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import ReasLib.AlgebraicGeometry.RootsOfUnity.Scheme

/-!
# The roots-of-unity group scheme

This module represents the group-valued roots-of-unity functor by an affine commutative group
scheme, identifies its multiplication on coordinate rings, and constructs arbitrary base changes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Limits
open scoped AlgebraicGeometry CategoryTheory.MonObj TensorProduct

universe u

namespace AlgebraicGeometry.RootsOfUnity

/-- The commutative group of `n`th roots of unity in the global sections of an object over `S`. -/
def functorOfPointsObj (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (T : (Over S)ᵒᵖ) : CommGrpCat.{u} :=
  CommGrpCat.of (rootsOfUnity n Γ((unop T).left, ⊤))

/-- Pullback of global sections induces the map on groups of roots of unity. -/
def functorOfPointsMap (S : Scheme.{u}) (n : ℕ) [NeZero n]
    {T T' : (Over S)ᵒᵖ} (f : T ⟶ T') :
    functorOfPointsObj S n T ⟶ functorOfPointsObj S n T' :=
  CommGrpCat.ofHom
    (restrictRootsOfUnity (Scheme.Γ.map f.unop.left.op).hom n)

namespace HomOver

end HomOver

namespace BaseChange

end BaseChange
end AlgebraicGeometry.RootsOfUnity
