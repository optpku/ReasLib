/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoordinateAxesQuotient.Space

/-!
# Henselian local ring of the coordinate-axes quotient

Elementary pointed étale charts describe the local ring at the origin of the quotient.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CoordinateAxesQuotient

/-- The residue-field scheme `Spec(κ(u))` of a point of a scheme over `Spec k`. -/
def residueOver {k : Type u} [Field k] (U : Over (Spec (.of k))) (u : U.left) : Over (Spec (.of k)) :=
  Over.mk (U.left.fromSpecResidueField u ≫ U.hom)

/-- The structure morphism of `residueOver U u` is `fromSpecResidueField` followed by `U.hom`. -/
theorem residueOver_hom {k : Type u} [Field k] (U : Over (Spec (.of k))) (u : U.left) :
    (residueOver U u).hom = U.left.fromSpecResidueField u ≫ U.hom := rfl

/-- The residue-field morphism `Spec(κ(u)) ⟶ U` over `Spec k`. -/
def residueι {k : Type u} [Field k] (U : Over (Spec (.of k))) (u : U.left) :
    residueOver U u ⟶ U :=
  Over.homMk (U.left.fromSpecResidueField u)

/-- The underlying scheme morphism of `residueι` is `fromSpecResidueField`. -/
theorem residueι_left {k : Type u} [Field k] (U : Over (Spec (.of k))) (u : U.left) :
    (residueι U u).left = U.left.fromSpecResidueField u := rfl

/-- The origin of `𝔸¹_k` is irreducible, as it is `Spec k`. -/
instance instIrreducibleSpace_affineLineOriginOver (k : Type u) [Field k] :
    IrreducibleSpace (affineLineOriginOver k).left := inferInstanceAs (IrreducibleSpace (Spec (CommRingCat.of k)))

end AlgebraicGeometry.AlgebraicSpace.CoordinateAxesQuotient
