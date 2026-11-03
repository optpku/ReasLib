/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cech.Exact
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.ExactComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cech cohomology as a delta functor

An exact ringed-site Cech complex on presheaf modules gives a cohomological delta functor by the
generic exact-complex construction. The geometric parameters only specialize that construction;
the long exact sequence machinery remains in `CohomologicalDeltaFunctor.ExactComplex`.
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
