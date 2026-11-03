/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Pi.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Ambient
public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import ReasLib.CategoryTheory.Sites.Family.Localization
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.DirectSum

/-!
# Ringed localization at a semi-representable family

The ringed site `(C / K, O_K)` with `O_K = j⁻¹ O_C` is built on the unringed site
`OverSite K`, together with the product decomposition of modules
and the morphisms of ringed topoi `j` and `f`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.SemiRepresentableFamily

noncomputable section

universe ι u v w z

namespace RingedSite.Localization.AtSR

open SemiRepresentableFamily (OverSite  overIncl overMap forget_comp_incl overMap_comp_incl)

end RingedSite.Localization.AtSR
