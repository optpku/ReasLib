/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.Normal
import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Dimension
import ReasLib.AlgebraicGeometry.Scheme.Normal.Components
import ReasLib.Topology.IrreducibleComponents
import ReasLib.Topology.IrreducibleCloseds.Soberification.Basic
import ReasLib.Topology.Noetherian.Basic

/-!
# Generic relative-dimension strata

This file relates global clopen strata for a relative dimension function to its local behavior at
generic points and records two standard sufficient conditions for such strata to exist.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A decomposition into clopen strata on which the generic relative dimension is constant. -/
structure GenericDimensionStratification {X S : Scheme.{u}} (f : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType f] (δ : S → ℤ) [IsDimensionFunction δ] where
  /-- The clopen stratum of generic relative dimension `n`. -/
  stratum : ℤ → X.Opens
  /-- The strata cover the source scheme. -/
  iSup_stratum : iSup stratum = ⊤
  /-- Distinct strata are disjoint. -/
  pairwise_disjoint :
    Pairwise (fun m n ↦ Disjoint (stratum m : Set X) (stratum n : Set X))
  /-- Every stratum is also closed. -/
  isClopen_stratum : ∀ n, IsClopen (stratum n : Set X)
  /-- Generic points in the `n`-th stratum have relative dimension `n`. -/
  relativeDimension_eq : ∀ n ξ, ξ ∈ (stratum n).genericPointsInAmbient →
    f.relativeDimensionFunction δ ξ = n

namespace GenericDimensionStratification

/-- Construct a generic-dimension stratification from an explicit family of clopen strata. -/
def ofStrata {X S : Scheme.{u}} (f : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType f] (δ : S → ℤ) [IsDimensionFunction δ]
    (U : ℤ → X.Opens) (cover : iSup U = ⊤)
    (disjoint : Pairwise (fun m n ↦ Disjoint (U m : Set X) (U n : Set X)))
    (clopen : ∀ n, IsClopen (U n : Set X))
    (dimension : ∀ n ξ, ξ ∈ (U n).genericPointsInAmbient →
      f.relativeDimensionFunction δ ξ = n) :
    f.GenericDimensionStratification δ where
  stratum := U
  iSup_stratum := cover
  pairwise_disjoint := disjoint
  isClopen_stratum := clopen
  relativeDimension_eq := dimension

end GenericDimensionStratification

/-- An integer is a generic-dimension index at a point when every irreducible component
through that point has that generic relative dimension. -/
def IsGenericDimensionIndex {X S : Scheme.{u}} (f : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ] (x : X) (n : ℤ) : Prop :=
  ∀ ξ : genericPoints X, x ∈ (genericPoints.component ξ : Set X) →
    f.relativeDimensionFunction δ ξ.1 = n

/-- A generic-dimension index specifies the relative dimension of every generic point of
an irreducible component through the given point. -/
theorem isGenericDimensionIndex_iff {X S : Scheme.{u}} (f : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ] (x : X) (n : ℤ) :
    IsGenericDimensionIndex f δ x n ↔
      ∀ ξ : genericPoints X, x ∈ (genericPoints.component ξ : Set X) →
        f.relativeDimensionFunction δ ξ.1 = n := Iff.rfl

/-- The open generic-dimension index locus is the interior of the points with that index. -/
def genericDimensionIndexLocus {X S : Scheme.{u}} (f : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ] (n : ℤ) : X.Opens :=
  ⟨interior {x | IsGenericDimensionIndex f δ x n}, isOpen_interior⟩

namespace GenericDimensionStratification

end GenericDimensionStratification

end AlgebraicGeometry.Scheme.Hom
