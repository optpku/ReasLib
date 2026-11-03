/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Topology.Category.TopCat.DiagramOpens.ConstantTopos

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace TopCat
open scoped Simplicial CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

variable (X : TopCat.{u})
variable [HasSheafify (zariskiTopology (constSpace X)) (Type u)]

/- Lemma 85.2.12. The constant simplicial space has a continuous and cocontinuous
projection, with constant inverse image, degree-zero lower shriek, and equalizer direct image. -/

section InverseImage

variable [HasWeakSheafify (zariskiTopology (constSpace X)) (Type u)]
variable [HasWeakSheafify (Opens.grothendieckTopology X) (Type u)]

end InverseImage

end CategoryTheory.SimplicialObject
