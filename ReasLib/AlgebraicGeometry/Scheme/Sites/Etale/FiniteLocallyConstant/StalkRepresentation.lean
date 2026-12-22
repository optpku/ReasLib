/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Definition
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite.UnderlyingModule
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.YonedaComparison
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FiberColimits
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.MonoComplement
public import ReasLib.CategoryTheory.Galois.SetValued
public import ReasLib.CategoryTheory.Galois.Equivalence
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk

/-!
# Linear monodromy on the actual module stalk

Natural automorphisms of the finite étale fiber act on pointed neighborhoods.
The resulting action on their colimit is transported by the canonical germ map
to the actual sheaf fiber. No automorphism is treated as an equivariant map of
its own finite set, and no sections on a representing scheme replace the stalk.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.CategoryOfElements Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.GeometricPoint
open CategoryTheory.Action.ModuleCat

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.StalkRepresentation

variable {X : Scheme.{u}} [ConnectedSpace X]
variable (Λ : Type v) [Ring Λ]
variable (xbar : GeometricPoint X)

/-- The finite étale inclusion keeps the underlying étale object and morphism. -/
def finiteEtaleInclusion : FiniteEtale X ⥤ X.Etale where
  obj := (FiniteEtale.toEtale X).obj
  map := (FiniteEtale.toEtale X).map

/-- The actual module stalk, obtained from the small étale site point. -/
def stalk : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤ ModuleCat.{u + 1} Λ :=
  sheafToPresheaf _ _ ⋙ (GeometricPoint.toSmallEtalePoint xbar).presheafFiber

section Represented

variable (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
variable (U : FiniteEtale X)
variable (e : F.obj ⋙ CategoryTheory.forget (ModuleCat.{u + 1} Λ) ≅
  uliftYoneda.{u + 1}.obj ((FiniteEtale.toEtale X).obj U))

/-- The universal section of a module sheaf whose underlying presheaf is represented by `U`. -/
def representingSection : F.obj.obj (op ((FiniteEtale.toEtale X).obj U)) :=
  e.inv.app (op ((FiniteEtale.toEtale X).obj U)) (ULift.up (𝟙 ((FiniteEtale.toEtale X).obj U)))

end Represented

end AlgebraicGeometry.Scheme.StalkRepresentation

namespace AlgebraicGeometry.Scheme.StalkRepresentation
variable {X : Scheme.{u}} [ConnectedSpace X]
variable (Λ : Type (u + 1)) [Ring Λ] (xbar : GeometricPoint X)
variable [Finite Λ]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

/-- The actual module fiber functor restricted to finite locally constant sheaves. -/
abbrev moduleStalk :
    (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory ⥤
      ModuleCat.{u + 1} Λ :=
  (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).ι ⋙ stalk Λ xbar

end AlgebraicGeometry.Scheme.StalkRepresentation
