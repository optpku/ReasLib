/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Composition.Pointwise
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Composition.Whiskering
public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Construction
public import Mathlib.CategoryTheory.Monad.Adjunction
public import ReasLib.CategoryTheory.Sites.AlgebraicSheaf.FreeAlgebra
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cotangent complexes of morphisms of commutative ring sheaves

This module owns the standard free-algebra resolution of a commutative algebra sheaf and the
associated complex of module sheaves `L_{B/A}`.  Geometric specializations to morphisms of
ringed topoi, spaces, and schemes consume this owner rather than rebuilding the resolution.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicTopology
open HomologicalComplex
open SheafOfModules.RingedSite
open scoped Simplicial ZeroObject

noncomputable section

universe u

namespace SheafOfModules.RingedSite.CotangentComplex

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]

/-- The free-forgetful adjunction for commutative algebra sheaves under a fixed ring sheaf. -/
def freeForgetAdjunction (A : Sheaf J CommRingCat.{u}) :
    Sheaf.composeAndSheafify J CommRingCat.free ⋙ Under.costar A ⊣
      Under.forget A ⋙ sheafCompose J (CategoryTheory.forget CommRingCat.{u}) :=
  (Sheaf.adjunction J CommRingCat.adj).comp (Under.costarAdjForget A)

/-- Reusable notation for the cotangent complex of a morphism of commutative ring sheaves. -/
scoped[SheafOfModules.RingedSite.CotangentComplex] notation:max "L(" φ ")" =>
  SheafOfModules.RingedSite.CotangentComplex.obj _ (Under.mk φ)

end SheafOfModules.RingedSite.CotangentComplex
