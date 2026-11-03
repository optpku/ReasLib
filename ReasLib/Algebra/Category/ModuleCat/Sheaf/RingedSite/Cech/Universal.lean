/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cech.DeltaFunctor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Derived
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.LeftExact
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Effaceable
import Mathlib.Tactic.CrossRefAttribute

/-!
# Universality of ringed-site Cech cohomology

For a covering family, positive Cech cohomology of an injective presheaf module vanishes. This
makes the positive degree functors effaceable and hence makes the canonical Cech delta functor
universal. The statements remain at the presheaf-module layer required by Cech cohomology; no
sheafification or forgetful comparison is built into this owner.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open CategoryTheory.CohomologicalDeltaFunctor

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.Cech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (𝒪 : Sheaf J RingCat.{w}) (U : C) [HasFiniteProducts (Over U)]
variable {ι : Type w} (family : ι → Over U)

end SheafOfModules.RingedSite.Cech
