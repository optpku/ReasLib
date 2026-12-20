/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Group.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Pullback

/-!
# Tangent spaces of group schemes

This file records the behavior of the tangent map of group multiplication at the identity.
-/

@[expose] public section

open CategoryTheory Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonObj
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.Scheme.Pullback

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.GroupTangent

/-- The source tangent space for multiplication at the identity pair is the tangent space of
`G ⊗ G` at that pair. -/
theorem mul_unitPair_tangentSource_eq
    {S : Scheme.{u}} (G : Over S) [GrpObj G] (s : S) :
    tangentSpaceAt (G ⊗ G).hom ((lift η[G] η[G]).left s) =
      tangentSpaceAt (μ[G].left ≫ G.hom) ((lift η[G] η[G]).left s) := by
  simpa using
    congrArg
      (fun f : (G ⊗ G).left ⟶ S ↦ tangentSpaceAt f ((lift η[G] η[G]).left s))
      (Over.w μ[G]).symm

/-- The target tangent space for multiplication at the identity pair is the tangent space at the
identity point. -/
theorem mul_unitPair_tangentTarget_eq
    {S : Scheme.{u}} (G : Over S) [GrpObj G] (s : S) :
    tangentSpaceAt G.hom (μ[G].left ((lift η[G] η[G]).left s)) =
      tangentSpaceAt G.hom (η[G].left s) := by
  simpa using congrArg (fun z ↦ tangentSpaceAt G.hom z) (mul_unitPair G s)

/-- The identity point of a group scheme lies over the chosen base point. -/
private theorem unitPoint_base_eq
    {S : Scheme.{u}} (G : Over S) [GrpObj G] (s : S) :
    G.hom (η[G].left s) = s := by
  -- Evaluating the section identity `η ≫ G.hom = 𝟙` at `s` identifies the base point of the
  -- identity section.
  change TopCat.Hom.hom G.hom.base (TopCat.Hom.hom (η[G].left).base s) = s
  exact congrArg (fun k : S ⟶ S ↦ TopCat.Hom.hom k.base s) (Over.w η[G])

/-- The right-unit section of multiplication on a group scheme. -/
private abbrev rightUnitSection {S : Scheme.{u}} (G : Over S) [GrpObj G] :
    G.left ⟶ (G ⊗ G).left :=
  (lift (𝟙 G) (toUnit G ≫ η[G])).left

/-- The left-unit section of multiplication on a group scheme. -/
private abbrev leftUnitSection {S : Scheme.{u}} (G : Over S) [GrpObj G] :
    G.left ⟶ (G ⊗ G).left :=
  (lift (toUnit G ≫ η[G]) (𝟙 G)).left

/-- Multiplication retracts the right-unit section on the underlying schemes. -/
private theorem rightUnitSection_retract
    {S : Scheme.{u}} (G : Over S) [GrpObj G] :
    rightUnitSection G ≫ μ[G].left = 𝟙 G.left := by
  -- The monoid-object right-unit law descends to the underlying scheme morphisms.
  have hsec_over : lift (𝟙 G) (toUnit G ≫ η[G]) ≫ μ[G] = 𝟙 G := by
    simpa using
      (CategoryTheory.MonObj.lift_comp_one_right
        (B := G) (f := 𝟙 G) (g := toUnit G))
  exact congrArg Over.Hom.left hsec_over

/-- Multiplication retracts the left-unit section on the underlying schemes. -/
private theorem leftUnitSection_retract
    {S : Scheme.{u}} (G : Over S) [GrpObj G] :
    leftUnitSection G ≫ μ[G].left = 𝟙 G.left := by
  -- The monoid-object left-unit law descends to the underlying scheme morphisms.
  have hsec_over : lift (toUnit G ≫ η[G]) (𝟙 G) ≫ μ[G] = 𝟙 G := by
    simpa using
      (CategoryTheory.MonObj.lift_comp_one_left
        (B := G) (f := toUnit G) (g := 𝟙 G))
  exact congrArg Over.Hom.left hsec_over

/-- The right-unit section induces a bijection on residue fields at the identity point. -/
private theorem rightUnitSection_residueFieldMap_bijective
    {S : Scheme.{u}} (G : Over S) [GrpObj G] (s : S) :
    Function.Bijective ((rightUnitSection G).residueFieldMap (η[G].left s)).hom := by
  -- Any section induces a bijection on residue fields at the point where it is evaluated.
  exact AlgebraicGeometry.Scheme.Hom.section_residueFieldMap_bijective
    (e := rightUnitSection G) (f := μ[G].left)
    (hsec := rightUnitSection_retract G) (y := η[G].left s)

/-- The left-unit section induces a bijection on residue fields at the identity point. -/
private theorem leftUnitSection_residueFieldMap_bijective
    {S : Scheme.{u}} (G : Over S) [GrpObj G] (s : S) :
    Function.Bijective ((leftUnitSection G).residueFieldMap (η[G].left s)).hom := by
  -- The same section argument applies to the left-unit section.
  exact AlgebraicGeometry.Scheme.Hom.section_residueFieldMap_bijective
    (e := leftUnitSection G) (f := μ[G].left)
    (hsec := leftUnitSection_retract G) (y := η[G].left s)

end AlgebraicGeometry.Scheme.GroupTangent
