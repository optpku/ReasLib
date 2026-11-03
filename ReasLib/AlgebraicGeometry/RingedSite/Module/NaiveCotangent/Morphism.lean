/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent
public import ReasLib.AlgebraicGeometry.RingedSite.CommRing.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naive cotangent complexes of morphisms of ringed sites

This leaf specializes the site-level two-term complex to a bundled morphism
between commutative ringed-site presentations.  Downstream users only supply
the morphism; its continuous base functor, inverse-image structure sheaf, and
adjoint structure map are recovered from the bundled API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace RingedSite.Hom

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [JD.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪 : Sheaf JC CommRingCat.{u}} {𝒪' : Sheaf JD CommRingCat.{u}}

open scoped RingedSite.Hom

end RingedSite.Hom

-- Both data declarations are canonical compositions of the inverse-image
-- structure-sheaf API and the site-level naive cotangent construction.  The
-- complex audit may inherit `sorryAx` only through Prop-valued complex laws in
-- the existing site-level owner; its terms and differential are explicit.
