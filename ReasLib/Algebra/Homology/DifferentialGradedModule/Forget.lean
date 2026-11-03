/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Preadditive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Underlying Complexes of Differential Graded Modules

This leaf owns the underlying cochain complex of a right differential graded module, the
faithful linear forgetful functor to cochain complexes, and the induced homology functors.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

namespace Hom

end Hom

end DifferentialGradedModule
