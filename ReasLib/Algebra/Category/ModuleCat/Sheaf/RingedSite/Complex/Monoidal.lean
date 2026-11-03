/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Symmetric
import Mathlib.Tactic.CrossRefAttribute

/-!
# Symmetric monoidal complexes of modules on a commutative ringed site

This is the direct import boundary for the canonical tensor product on module sheaves and its
Koszul totalization to cochain complexes.  Downstream files only need to assume a closed structure
on the complex category; its monoidal and symmetric structures are inferred here.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite (ringedSiteModuleCategory ringSheaf)

noncomputable section

universe u v w

namespace RingedSite.CochainComplex

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose
  (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable (O : Sheaf J CommRingCat.{w})

namespace IntGraded

end IntGraded

end RingedSite.CochainComplex
