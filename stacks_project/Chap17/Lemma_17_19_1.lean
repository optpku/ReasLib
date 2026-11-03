/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.ExtensionByInitial.Presentation
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace
open scoped TopCat

noncomputable section

universe u

variable {X : TopCat.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) (Type u)]
variable (B : Set (Opens X)) (hB : Opens.IsBasis B)
variable (F : TopCat.Sheaf (Type u) X)

/- Lemma 17.19.1: every sheaf of sets on `X` is an epimorphic image of a coproduct of
lower-shriek extensions `j![U i, S i]`, where each `U i` belongs to the chosen basis and each
`S i` is finite. -/

/- The reusable owner chooses the canonical index of all basis sections and constructs the
coproduct source and epimorphism explicitly. -/
#check @TopCat.Sheaf.ExtensionByInitial.Constant.BasisSection

end

end
