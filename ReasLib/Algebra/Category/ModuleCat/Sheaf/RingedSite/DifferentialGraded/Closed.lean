/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntClosed
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Symmetric
import Mathlib.Tactic.CrossRefAttribute

/-!
# Closed cochain complexes of module sheaves on a ringed site

This file registers the ringed-site specialization of the generic cochain internal Hom. It also
exposes the canonical right-oriented internal-Hom owner used by balanced tensor products of
differential graded bimodules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.Cochain

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose
  (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O : Sheaf J CommRingCat.{max u v}}

#guard_msgs(drop info) in
#synth HasEqualizers
  (CochainComplex (ringedSiteModuleCategory J O) ℤ)
#guard_msgs(drop info) in
#synth HasCoequalizers
  (CochainComplex (ringedSiteModuleCategory J O) ℤ)

end SheafOfModules.RingedSite.Cochain

end
