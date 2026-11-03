/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import ReasLib.AlgebraicGeometry.FormalDeformation.Completion
public import ReasLib.AlgebraicGeometry.FormalDeformation.Filtration

/-!
# Formal objects along a general maximal-adic equivalent filtration

Objects of `hat F_I(R)` are sequential inverse systems in `F` lying over the
truncations `R ⧸ I n`. Morphisms are stagewise maps lying over identities.
-/

@[expose] public section

open CategoryTheory IsLocalRing Opposite

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{v} F]

namespace FormalObject

open CompleteLocalAlgCat

namespace Along

variable  {R : CompleteLocalAlgCat Λ k}
  {I : AdicIdealFiltration R}

end Along

end FormalObject
