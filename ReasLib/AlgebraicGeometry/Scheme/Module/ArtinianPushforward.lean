/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.RingTheory.Artinian.Defs
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent

/-!
# Artinian-spectrum coherent pushforwards

Quasi-coherent modules on a scheme that are isomorphic to the pushforward of a
coherent module from the spectrum of an Artinian ring, and their filtered colimits.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

namespace AlgebraicGeometry.Scheme.QCoh

/-- The object property of quasi-coherent modules isomorphic to the pushforward of a
coherent module along a morphism from the spectrum of an Artinian ring. -/
def isArtinianSpecCoherentPushforward (S : Scheme.{u}) : ObjectProperty (QCoh S) :=
  fun F ↦
    ∃ (A : CommRingCat.{u}) (_ : IsArtinianRing A) (f : Spec A ⟶ S)
      (G : (Spec A).Modules) (_ : G.IsCoherent),
      Nonempty (F.obj ≅ (Modules.pushforward f).obj G)

namespace isArtinianSpecCoherentPushforward

end isArtinianSpecCoherentPushforward

end AlgebraicGeometry.Scheme.QCoh
