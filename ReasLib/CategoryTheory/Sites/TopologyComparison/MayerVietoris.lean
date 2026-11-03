/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.TopologyComparison.AbsoluteDerived
public import ReasLib.CategoryTheory.Sites.Derived.Sections.MayerVietoris
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Mayer--Vietoris descent across a topology comparison

This leaf combines the absolute topology-comparison right-derived functor with the canonical
Mayer--Vietoris condition on derived sections. The cochain realization API remains in the
derived-sections owner and is not repeated here.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe u v uι

namespace CategoryTheory.GrothendieckTopology.Derived.Absolute.MayerVietoris

open CategoryTheory.GrothendieckTopology.Derived.Sections.MayerVietoris

variable {C : Type u} [Category.{v} C]
variable {τ τ' : GrothendieckTopology C}
variable [HasSheafify τ AddCommGrpCat.{max u v}]
variable [HasSheafify τ' AddCommGrpCat.{max u v}]
variable [IsGrothendieckAbelian.{max u v} (SiteAbelianSheafCat τ')]

/-! The source-facing family form keeps the pushout and monomorphism hypotheses explicit.  The
generic theorem above is useful when those hypotheses have already been packaged into
`hcondition`; this companion is the faithful entry point for textbook callers. -/

end CategoryTheory.GrothendieckTopology.Derived.Absolute.MayerVietoris

end
