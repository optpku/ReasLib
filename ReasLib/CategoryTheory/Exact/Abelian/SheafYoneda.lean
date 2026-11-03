/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Exact.Abelian
public import ReasLib.CategoryTheory.Exact.SheafYoneda
public import ReasLib.CategoryTheory.Exact.Site.FiniteRefinement
public import ReasLib.CategoryTheory.Functor.Exactness

@[expose] public section

/-!
# Sheaf-Valued Yoneda for Abelian Categories

The additive Yoneda embedding of an abelian category lands in sheaves for the singleton-
epimorphism topology.  This specialization of the exact-structure Yoneda embedding is fully
faithful and exact, and its site has enough points.
-/

open CategoryTheory Limits

universe u v

noncomputable section

namespace CategoryTheory.Abelian

variable (A : Type u) [Category.{v} A] [Abelian A]

end CategoryTheory.Abelian
