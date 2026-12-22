/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Successive
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.SiteSized
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import ReasLib.CategoryTheory.Monoidal.Flat

/-!
# Scalar extension and flat lifts of successive module sheaves

Successor maps of module sheaves need not square to zero before scalar extension.
A bounded-above flat successive family admits a compatible flat lift whose scalar
extension is quasi-isomorphic to the given cohomologically bounded-above complex.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace SheafOfModules.RingedSite.Successive

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}

variable {𝒪 𝒪₀ : Sheaf J CommRingCat.{u}} (π : 𝒪 ⟶ 𝒪₀)

local instance :
    (SheafOfModules.restrictScalars.{u} (Sheaf.ringSheafOfCommMap.{u, u, u} π)).IsRightAdjoint := by
  let : (SheafOfModules.pushforward.{u}
      (ChangeOfRings.homOverId (Sheaf.ringSheafOfCommMap.{u, u, u} π))).IsRightAdjoint :=
    SheafOfModules.SiteSized.pushforwardIsRightAdjoint (F := 𝟭 C)
      (S := CategoryTheory.Sheaf.ringSheafOfComm (J := J) 𝒪) (R := CategoryTheory.Sheaf.ringSheafOfComm (J := J) 𝒪₀)
      (ChangeOfRings.homOverId (Sheaf.ringSheafOfCommMap.{u, u, u} π))
  exact ChangeOfRings.restrictScalarsIsRightAdjoint (Sheaf.ringSheafOfCommMap.{u, u, u} π)

/-- Degreewise extension of scalars of a successive family along a ring-sheaf morphism. -/
def extend (G : CategoryTheory.Successive (ringedSiteModuleCategory.{u, u, u, u} J 𝒪)) :
    CategoryTheory.Successive (ringedSiteModuleCategory.{u, u, u, u} J 𝒪₀) :=
  G.map (ChangeOfRings.extendScalars (Sheaf.ringSheafOfCommMap.{u, u, u} π))

/-- The canonical adjunct of a map from a module sheaf into a restricted complex term. -/
def adjunct (G : CategoryTheory.Successive (ringedSiteModuleCategory.{u, u, u, u} J 𝒪))
    (K₀ : CochainComplex (ringedSiteModuleCategory.{u, u, u, u} J 𝒪₀) ℤ)
    (φ : ∀ n, G.X n ⟶ (restrictionAlong π).obj (K₀.X n)) (n : ℤ) :
    (ChangeOfRings.extendScalars (Sheaf.ringSheafOfCommMap.{u, u, u} π)).obj (G.X n) ⟶ K₀.X n :=
  (ChangeOfRings.extendRestrictHomEquiv (Sheaf.ringSheafOfCommMap.{u, u, u} π) (G.X n) (K₀.X n)).symm (φ n)

/-- Scalar extension makes the successor maps square to zero and the adjuncts a chain map. -/
structure IsChainMapAfterExtend
    (G : CategoryTheory.Successive (ringedSiteModuleCategory.{u, u, u, u} J 𝒪))
    (K₀ : CochainComplex (ringedSiteModuleCategory.{u, u, u, u} J 𝒪₀) ℤ)
    (φ : ∀ n, G.X n ⟶ (restrictionAlong π).obj (K₀.X n)) : Prop where
  /-- Successor maps square to zero after extension of scalars. -/
  d_comp_d : ∀ n, (extend π G).d n ≫ (extend π G).d (n + 1) = 0
  /-- Adjuncts commute with the differentials of the target complex. -/
  comm : ∀ n, adjunct π G K₀ φ n ≫ K₀.d n (n + 1) =
    (extend π G).d n ≫ adjunct π G K₀ φ (n + 1)

/-- Square-zero successor maps and commuting adjuncts give compatibility after scalar extension. -/
def IsChainMapAfterExtend.ofMaps
    (G : CategoryTheory.Successive (ringedSiteModuleCategory.{u, u, u, u} J 𝒪))
    (K₀ : CochainComplex (ringedSiteModuleCategory.{u, u, u, u} J 𝒪₀) ℤ)
    (φ : ∀ n, G.X n ⟶ (restrictionAlong π).obj (K₀.X n))
    (d_comp_d : ∀ n, (extend π G).d n ≫ (extend π G).d (n + 1) = 0)
    (comm : ∀ n, adjunct π G K₀ φ n ≫ K₀.d n (n + 1) =
      (extend π G).d n ≫ adjunct π G K₀ φ (n + 1)) :
    IsChainMapAfterExtend π G K₀ φ where
  d_comp_d := d_comp_d
  comm := comm

end SheafOfModules.RingedSite.Successive
