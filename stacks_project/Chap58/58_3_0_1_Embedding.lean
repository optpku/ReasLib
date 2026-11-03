/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.AutEmbedding

@[expose] public section

universe u v w z

namespace CategoryTheory

namespace Functor

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D] (F : C ⥤ D)

variable (σ τ : Aut F) (X : C)

end Functor

end CategoryTheory
