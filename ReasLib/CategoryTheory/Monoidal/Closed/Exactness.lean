/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import ReasLib.CategoryTheory.Functor.Exactness.Additive
public import ReasLib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness of internal Hom

Internal Hom preserves limits in its target and converts colimits in its source into limits.
For an abelian braided closed monoidal category, these facts give canonical additive and
left-exact functors in both variables, together with short-exact-sequence interfaces.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.MonoidalClosed

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [MonoidalClosed A]

section Abelian

variable [Abelian A]

namespace InternalHom

end InternalHom

end Abelian

end CategoryTheory.MonoidalClosed
