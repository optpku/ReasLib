/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.WithBotTop
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction

/-!
# Delta dimension of closed subsets and subschemes

Let `X ⟶ S` be locally of finite type with `S` universally catenary and equipped
with a dimension function `δ`. The delta dimension of an irreducible closed
subset of `X` is the value of the relative dimension function at its generic
point. This adds the residue field transcendence degree at that point to the
value of `δ` at its image.

For a closed subscheme of `X`, the delta dimension is the extended-integer
supremum of these relative dimension values over its generic points.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The `δ`-dimension of an irreducible closed subset, computed using its generic point and
the relative dimension function induced by `f`. -/
noncomputable def deltaDimension
    {X S : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ]
    (Z : TopologicalSpace.IrreducibleCloseds X) : ℤ :=
  f.relativeDimensionFunction δ Z.isIrreducible.genericPoint

/-- The `δ`-dimension of a closed subscheme is the extended-integer supremum of the relative
dimension function at its generic points. -/
noncomputable def closedSubschemeDeltaDimension
    {X S : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ] (Z : X.IdealSheafData) : EInt :=
  ⨆ η : genericPoints Z.subscheme,
    (f.relativeDimensionFunction δ (Z.subschemeι η.1) : EInt)

end AlgebraicGeometry.Scheme.Hom
