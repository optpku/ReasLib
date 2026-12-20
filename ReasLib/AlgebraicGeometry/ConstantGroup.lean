/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.AlgebraicGeometry.Limits

/-!
# Constant schemes attached to groups

The constant scheme of a group `G` is the coproduct of copies of
`Spec ℤ` indexed by `G`, with the fold map as its structure morphism.
For a test scheme over a base, locally constant functions into `G` form
a group under pointwise multiplication. Precomposition pulls these
functions back along morphisms, and each value has an open fiber.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry CategoryTheory.MonObj MonoidalCategory

universe u

namespace AlgebraicGeometry.ConstantGroup

/-- The constant scheme attached to `G` is the coproduct of copies of `Spec ℤ`
indexed by the elements of `G`. -/
noncomputable def scheme (G : GrpCat.{u}) : Scheme.{u} :=
  ∐ fun _ : G ↦ Spec (.of (ULift.{u} ℤ))

/-- The constant scheme over `Spec ℤ`, with the fold map as structure morphism. -/
noncomputable def schemeOverSpecZ (G : GrpCat.{u}) :
    Over (Spec (.of (ULift.{u} ℤ))) :=
  Over.mk (Sigma.desc fun _ : G ↦ 𝟙 (Spec (.of (ULift.{u} ℤ))))

/-- Precomposition of locally constant functions along a morphism over `S`. -/
def pointsMap {S : Scheme.{u}} (G : GrpCat.{u}) {T T' : Over S} (f : T ⟶ T') :
    GrpCat.of (LocallyConstant T'.left G) ⟶ GrpCat.of (LocallyConstant T.left G) :=
  GrpCat.ofHom (LocallyConstant.comapMonoidHom f.left.base.hom)

/-- The inverse image of one value of a locally constant function, as an open subscheme. -/
def fiber {S : Scheme.{u}} (G : GrpCat.{u}) (T : Over S)
    (a : LocallyConstant T.left G) (g : G) : T.left.Opens :=
  ⟨a ⁻¹' {g}, a.isLocallyConstant {g}⟩

end AlgebraicGeometry.ConstantGroup
