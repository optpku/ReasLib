/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ClosedOpen

/-!
# Compatibility checks for the complementary closed/open construction
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Pretriangulated CategoryTheory.Localization
open AlgebraicGeometry ComplexShape

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale

#check (etaleModuleSheaf_hasZeroMorphisms : ∀ (Y : Scheme.{u}) (Λ : Type v),
  [CommRing Λ] → [Abelian (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ))] →
    HasZeroMorphisms (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ)))

#check moduleClosedOpenClosed

#check moduleClosedOpenUnitNat

#check moduleClosedOpenUnit

#check etaleDerivedClosedOpenClosed

end AlgebraicGeometry.Scheme.Etale
