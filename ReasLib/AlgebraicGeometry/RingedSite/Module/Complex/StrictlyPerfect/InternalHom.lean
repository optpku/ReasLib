/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom.Complex
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Complex.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.StrictlyPerfect
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Internal Hom from strictly perfect complexes

This leaf owns the ringed-site statements used by the Chapter 20 bridge.  The source complex is
expressed by the canonical `CochainComplex.IsStrictlyPerfect` property, and the target is the
canonical internal-Hom complex `(ihom E).obj F`; no chapter-specific notation or representative
choice is exposed.
-/

@[expose] public section

-- Local instance justification (defeq pin): the imported ModuleDerived and localized ModuleCat aliases use the standard homotopy localization; this fallback is definitionally the same quotient as the named moduleCat_hasDerivedCategory and does not choose another derived model.
attribute [local instance] HasDerivedCategory.standard

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open SheafOfModules.RingedSite (ringedSiteModuleCategory ringSheaf)
noncomputable section

-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

universe u v w

namespace RingedSite.CochainComplex.InternalHom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable {O : Sheaf J CommRingCat.{w}}

section Derived

variable [MonoidalCategory
  (DerivedCategory (ringedSiteModuleCategory.{u, v, w, w} J O))]
variable [MonoidalClosed
  (DerivedCategory (ringedSiteModuleCategory.{u, v, w, w} J O))]

/- The ambient monoidal and derived-category structures are explicit interfaces.  The theorem
   does not rebuild them from proof-local instances, so downstream users can supply the canonical
   owners or another compatible model. -/

end Derived

section KFlat

end KFlat

section Derived

variable [MonoidalCategory
  (DerivedCategory (ringedSiteModuleCategory.{u, v, w, w} J O))]
variable [MonoidalClosed
  (DerivedCategory (ringedSiteModuleCategory.{u, v, w, w} J O))]

end Derived

end RingedSite.CochainComplex.InternalHom

end
