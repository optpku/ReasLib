/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Exactness.Additive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of Exact Functors

This leaf records closure of finite-limit and finite-colimit exactness under
functor composition, with separate left and right exact APIs.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

noncomputable section

namespace CategoryTheory

namespace LeftExactFunctor

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {D : Type u₃} [Category.{v₃} D]

/-- The bundled composite of two left exact functors. -/
@[stacks 015F "composition of bundled left exact functors"]
noncomputable abbrev comp (F : LeftExactFunctor A B) (G : LeftExactFunctor B D) :
    LeftExactFunctor A D :=
  ((LeftExactFunctor.whiskeringLeft A B D).obj F).obj G

end LeftExactFunctor

namespace RightExactFunctor

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {D : Type u₃} [Category.{v₃} D]

/-- The bundled composite of two right exact functors. -/
@[stacks 015F "composition of bundled right exact functors"]
noncomputable abbrev comp (F : RightExactFunctor A B) (G : RightExactFunctor B D) :
    RightExactFunctor A D :=
  ((RightExactFunctor.whiskeringLeft A B D).obj F).obj G

end RightExactFunctor

namespace ExactFunctor

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {D : Type u₃} [Category.{v₃} D]

/-- The bundled composite of two exact functors.  Bundling owns the canonical
finite-limit and finite-colimit instances, so downstream APIs do not need
local instances for the underlying composite. -/
@[stacks 015F "composition of bundled exact functors"]
noncomputable abbrev comp (F : ExactFunctor A B) (G : ExactFunctor B D) :
    ExactFunctor A D :=
  ((ExactFunctor.whiskeringLeft A B D).obj F).obj G

end ExactFunctor

end CategoryTheory
