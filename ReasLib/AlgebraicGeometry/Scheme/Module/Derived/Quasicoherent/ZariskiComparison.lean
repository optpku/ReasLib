/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.SheafEquivalence
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Equivalence
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Derived quasi-coherent comparison with the small Zariski site

The identity comparison on opens and the canonical maps on global sections identify
the quasi-coherent derived categories of a scheme and its small Zariski ringed site.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Opposite
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace DerivedQCoh

namespace ZariskiSite

end ZariskiSite

/-- An equivalence of categories preserves finite limits and finite colimits. -/
private theorem exact_of_isEquivalence
    {A : Type*} [Category A] {B : Type*} [Category B]
    (F : A ⥤ B) [hF : F.IsEquivalence] : exactFunctor A B F := by
  change PreservesFiniteLimits F ∧ PreservesFiniteColimits F
  exact ⟨inferInstance, inferInstance⟩

namespace schemeToZariski

end schemeToZariski

namespace schemeToZariski

end schemeToZariski

end DerivedQCoh

end AlgebraicGeometry.Scheme
