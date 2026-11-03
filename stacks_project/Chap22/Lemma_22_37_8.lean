/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Morita.Tensor
public import ReasLib.Algebra.Homology.CochainDGAlgebra.KFlat.DegreeZero
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.DegreeZero
import StacksCheckRecall

@[expose] public section

noncomputable section

universe uR uA uB

open CategoryTheory
open scoped ModuleCat.Algebra

variable {R : Type uR} [CommRing R]
variable {A : Type uA} [Ring A] [Algebra R A]
variable {B : Type uB} [Ring B] [Algebra R B]

/- Lemma 22.37.8 (1) (09SC): ordinary derived Morita equivalence is characterized by a perfect
weak generator with the prescribed shifted endomorphisms. -/

#check @DerivedCategory.Morita.IsTiltingFor

variable [Module.Flat R B]

/- Lemma 22.37.8 (2) (09SC): over an `R`-flat target algebra, ordinary derived Morita
equivalence is equivalent to realization by derived tensoring with a DG bimodule complex
between the degree-zero DGA models. -/

