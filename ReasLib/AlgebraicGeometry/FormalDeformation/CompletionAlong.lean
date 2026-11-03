/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.AlgebraicGeometry.FormalDeformation.FiltrationEquivalence
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic

/-!
# Completion along a family of filtrations

This module constructs the total category of formal objects indexed by an
objectwise family of ideal filtrations and compares it with ordinary completion.
-/

@[expose] public section
noncomputable section

open CategoryTheory CompleteLocalAlgCat
open scoped BasedFunctor

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{v} F]

namespace FormalObject

namespace AlongOver

variable {I : ∀ R : CompleteLocalAlgCat Λ k, AdicIdealFiltration R}

end AlongOver

end FormalObject

namespace CategoryTheory.Functor

end CategoryTheory.Functor

namespace FormalObject.AlongOver

variable {I : ∀ R : CompleteLocalAlgCat Λ k, AdicIdealFiltration R}

end FormalObject.AlongOver

end
