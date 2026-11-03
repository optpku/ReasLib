/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Relocalization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
public import ReasLib.CategoryTheory.Sites.EnoughObjects
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Family

/-!
# Fiberwise weak Serre subcategories with bounded cohomology

A family `A_U ⊂ Mod(O_U)` of weak Serre subcategories on the localizations of a ringed site,
stable under restriction and local for covering sieves, together with fiberwise
bounded-cohomology data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open RingedSite
open RingedSite.Hom
open RingedSite.Localization
open RingedSite.ToposHom

noncomputable section

universe wι u v w

namespace RingedSite

variable [UnivLE.{max u v, w}]

namespace FiberwiseSerre

universe ι

end FiberwiseSerre

end RingedSite

end
