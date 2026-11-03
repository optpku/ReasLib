/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DeltaDimension

@[expose] public section

universe u

open AlgebraicGeometry

#check (AlgebraicGeometry.Scheme.Hom.deltaDimension :
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ],
    TopologicalSpace.IrreducibleCloseds X → ℤ)

#check (AlgebraicGeometry.Scheme.Hom.closedSubschemeDeltaDimension :
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ], X.IdealSheafData → EInt)

