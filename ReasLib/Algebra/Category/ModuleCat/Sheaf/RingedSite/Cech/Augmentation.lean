/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cech
import Mathlib.Tactic.CrossRefAttribute

/-!
# The augmented free Cech chain

This leaf owns the degree-zero augmentation of the free ringed-site Cech chain.  The chain is
formed in presheaves of modules, so its target is the presheaf module underlying the structure
ring, rather than a sheaf-module object.  Exactness of the augmented chain is deliberately not
asserted at this site-generic layer: it needs geometric hypotheses (for example, the open-set
extension-by-zero calculation used in Chapter 20).
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits

noncomputable section

universe u

namespace SheafOfModules.RingedSite.Cech

variable {D : Type u} [Category.{u} D] {K : GrothendieckTopology D}
variable (𝒪 : Sheaf K RingCat) (U : D) [HasFiniteProducts (Over U)]
variable {ι : Type u} (family : ι → Over U)

end SheafOfModules.RingedSite.Cech
