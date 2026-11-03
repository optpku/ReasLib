/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import stacks_project.Chap36.«36_3_5_1_DerivedQCoh»
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.Tensor

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory
open DerivedCategory.TStructure
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.ModuleDerived
open CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

/- Lemma 36.26.3 (1): pointwise cohomology base change is preserved after derived tensoring
by a complex with quasicoherent cohomology. -/

/- Lemma 36.26.3 (2): pointwise cohomology base change is preserved by derived internal Hom
from a perfect ambient derived module. -/

/- Lemma 36.26.3 (3): if `K` is bounded below, pointwise cohomology base change is
preserved by derived internal Hom from a pseudo-coherent ambient derived module. -/

end
