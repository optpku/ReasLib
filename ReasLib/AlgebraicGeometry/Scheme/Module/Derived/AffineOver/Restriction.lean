/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AffineOver
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.CommRing
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.Chaotic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.SiteModels
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Continuous
public import ReasLib.CategoryTheory.Sites.AlmostCocontinuous.Exactness
public import ReasLib.CategoryTheory.Sites.Chaotic

/-!
# Restriction from all affine schemes to affine opens

This module constructs continuous restriction from the chaotic category of all affine schemes
over a scheme to its chaotic category of affine opens, together with its derived functor.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.ObjectProperty
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

namespace AffineOverQC

end AffineOverQC

end AlgebraicGeometry.Scheme.DerivedQCoh
