/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.ResidueChange.Properties
import StacksCheckRecall

/-!
# Preservation of deformation conditions under residue-field change
-/

@[expose] public section

open CategoryTheory Functor ArtinianLocalAlgCat

universe u v w

variable (Λ k l : Type u) [CommRing Λ] [IsNoetherianRing Λ]
  [Field k] [Algebra Λ k] [Module.Finite Λ k]
  [Field l] [Algebra Λ l] [Module.Finite Λ l]
  [Algebra k l] [IsScalarTower Λ k l] [Module.Finite k l]
variable {F : Type v} [Category.{w} F] 

section Predeformation

/- Lemma 90.29.2 (2): Residue-field change preserves IsPredeformationCategory. -/

end Predeformation

section S1

/- Lemma 90.29.2 (3): Residue-field change preserves HasSchlessingerS1. -/

end S1

section S2

/- Lemma 90.29.2 (4): Residue-field change preserves HasSchlessingerS2. -/

end S2

section RS

/- Lemma 90.29.2 (5): Residue-field change preserves HasRimSchlessinger. -/

end RS

