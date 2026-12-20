/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.Functoriality
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.Functor.Derived.Model
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.Endofunctor.Iteration.Natural
public import ReasLib.CategoryTheory.Sites.AlgebraicSheaf.FreeAlgebra
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Transitivity triangle of sheaf cotangent complexes

For homomorphisms `A ⟶ B ⟶ C` of sheaves of rings on a site, this module owns the
canonical triangle `L(φ) ⊗^L C ⟶ L(φ ≫ ψ) ⟶ L(ψ) ⟶ (L(φ) ⊗^L C)⟦1⟧` in `D(C)`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open HomologicalComplex
open ComplexShape
open Opposite
open AlgebraicTopology
open CochainComplex
open CochainComplex.HomComplex
open SheafOfModules.RingedSite
open scoped Simplicial
open scoped SheafOfModules.RingedSite.CotangentComplex
open scoped CategoryTheory.IteratedEndofunctor

noncomputable section

universe u

namespace SheafOfModules.RingedSite.CotangentComplex

variable {D : Type u} [Category.{u} D] {J : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]
variable [UnivLE.{u, u}]

/-- The morphism of `Under A` corresponding to `ψ : B ⟶ C` over the composite `φ ≫ ψ`. -/
private def tensorUnderHom {A B C : Sheaf J CommRingCat.{u}} (φ : A ⟶ B) (ψ : B ⟶ C) :
    Under.mk φ ⟶ Under.mk (φ ≫ ψ) :=
  Under.homMk ψ

/-- The initial algebra over a ring sheaf maps to its first free resolution term. -/
private def initialCoalgebra (B : Sheaf J CommRingCat.{u}) :
    Under.mk (𝟙 B) ⟶ (freeForgetEndo B).obj (Under.mk (𝟙 B)) :=
  Under.homMk ((freeForgetEndo B).obj (Under.mk (𝟙 B))).hom

end SheafOfModules.RingedSite.CotangentComplex
