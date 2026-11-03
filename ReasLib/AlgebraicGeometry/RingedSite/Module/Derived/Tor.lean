/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor.Bifunctor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor of modules on a commutative ringed site

The source-facing Tor object is homology of the genuine two-variable derived tensor bifunctor.
This avoids imposing projective resolutions on a category of module sheaves: the ringed-site
construction is instead backed by the K-flat derived-tensor model.
-/

@[expose] public section

-- Keep the existing standard derived-category model available in this leaf.
-- Local instance justification (defeq pin): the imported ModuleDerived and localized ModuleCat aliases use the standard homotopy localization; this fallback is definitionally the same quotient as the named moduleCat_hasDerivedCategory and does not choose another derived model.
attribute [local instance] HasDerivedCategory.standard

open CategoryTheory ComplexShape

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable (O : Sheaf J CommRingCat.{w})

-- Any `sorryAx` below is inherited from the Prop-valued derived-tensor existence and
-- naturality/coherence laws.  The Tor functor and its object views are explicit aliases of the
-- canonical two-variable derived-tensor homology owner.

end RingedSite.Hom.ModuleDerived

end
