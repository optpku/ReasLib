/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Descent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous.Quasicoherent
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.QCoh

/-- Quasi-coherence as an object property on the fibres of the module-sheaf
pseudofunctor. -/
def descentObjectProperty : Modules.descentPseudofunctor.ObjectProperty where
  prop X := Scheme.quasiCoherentModuleProperty X.as.unop

end AlgebraicGeometry.Scheme.QCoh
