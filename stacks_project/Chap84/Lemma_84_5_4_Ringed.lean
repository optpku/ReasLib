/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.ModuleComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AtlasModuleComparison

/-! # Atlas ringed-site compatibility -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open RingedSite.Hom RingedSite.Cocontinuous

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale

variable {S : Scheme.{u}}

/-!
These six names are chapter-level aliases for the Atlas owner.  They do not
collide with the Big-site owners and preserve the public interface used by
older Chapter 84 facades.
-/

end AlgebraicGeometry.AlgebraicSpace.Etale

/-!
The four colliding module constructions are genuinely the Atlas-site objects,
whose domain uses `Atlas.overEtaleRingedSite`.  They are therefore exposed
under a chapter-local namespace instead of being given the Big-site owner
names in `AlgebraicGeometry.AlgebraicSpace.Etale`.
-/

namespace StacksProject.Chap84.Lemma_84_5_4_Ringed

open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open RingedSite.Hom RingedSite.Cocontinuous

variable {S : Scheme.{u}}

end StacksProject.Chap84.Lemma_84_5_4_Ringed

end

end
