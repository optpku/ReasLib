/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Stupid.Functor
public import ReasLib.CategoryTheory.Filtration.Complex.NegStage

/-!
# Brutal truncation stages and towers

The primitive owner of a brutal lower truncation is a stage of the stupid
filtration.  This file specializes the neutral negative-stage diagram and
retains an explicit comparison to mathlib's `HomologicalComplex.stupidTrunc`
model.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Brutal

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Stage

/-- The brutal lower truncation of `K` retaining degrees at least `p`, modeled as a stage of the
stupid filtration. -/
@[stacks 0D8Z]
abbrev obj (K : CochainComplex A ℤ) (p : ℤ) : CochainComplex A ℤ :=
  K.stupidFiltration.stage p

/-- The canonical map from the `q`-stage to the `p`-stage for `p ≤ q`. -/
@[stacks 0D8Z]
noncomputable abbrev comparison (K : CochainComplex A ℤ) {p q : ℤ} (hpq : p ≤ q) :
    obj K q ⟶ obj K p :=
  K.stupidFiltration.stageComparison hpq

/-- The canonical inclusion of a brutal stage into the original cochain complex. -/
@[stacks 0D8Z]
noncomputable abbrev ι (K : CochainComplex A ℤ) (p : ℤ) : obj K p ⟶ K :=
  K.stupidFiltration.stageInclusion p

/-- The canonical identification of an active stage term with the corresponding term of `K`. -/
noncomputable abbrev xIso (K : CochainComplex A ℤ) (p i : ℤ) (hpi : p ≤ i) :
    (obj K p).X i ≅ K.X i :=
  StupidFiltration.stageActiveIso K p i hpi

end Stage

namespace Tower

/-- The cutoff of the `n`th brutal truncation stage. -/
abbrev index (n : ℕ) : ℤ := FilteredComplex.NegStage.index n

/-- The `n`th brutal truncation stage, retaining degrees at least `-n`. -/
@[stacks 0D8Z]
abbrev obj (K : CochainComplex A ℤ) (n : ℕ) : CochainComplex A ℤ :=
  FilteredComplex.NegStage.obj K.stupidFiltration n

/-- The inclusion of a brutal tower stage into the original complex. -/
@[stacks 0D8Z]
noncomputable abbrev ι (K : CochainComplex A ℤ) (n : ℕ) : obj K n ⟶ K :=
  FilteredComplex.NegStage.ι K.stupidFiltration n

namespace ToConst

end ToConst

end Tower

end CategoryTheory.CochainComplex.Brutal
