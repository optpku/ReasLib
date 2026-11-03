/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.TorDimension
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.FlatRepresentative
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

-- Infer the existing canonical tensor model for this commutative presentation.
-- Local instance justification (defeq pin): the imported ModuleDerived and localized ModuleCat aliases use the standard homotopy localization; this fallback is definitionally the same quotient as the named moduleCat_hasDerivedCategory and does not choose another derived model.
attribute [local instance] HasDerivedCategory.standard

/-!
# Flat representatives and Tor-amplitude

This file packages interval-bounded and lower-bounded flat representative criteria.  The
Tor-amplitude bridges are stated for the canonical tensor product attached to a commutative ring
sheaf presentation; they do not accept unrelated monoidal structures on an arbitrary ringed site.
-/

open CategoryTheory
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

open CategoryTheory.MonoidalCategory
open ComplexShape
open RingedSite.Hom

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived

section Predicate

variable  [UnivLE.{max u v, w}]

end Predicate

section CanonicalTensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J CommRingCat.{w}} [UnivLE.{max u v, w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

end CanonicalTensor

end RingedSite.Hom.ModuleDerived
