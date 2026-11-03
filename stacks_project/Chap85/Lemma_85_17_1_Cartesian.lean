/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family.Simplicial.Cartesian

/-!
# Cartesian sheaves on a fiberwise total site

A sheaf on the Grothendieck total site of a fiberwise simplicial site is cartesian when every
simplex-operator comparison `F(φ) : f_φ⁻¹ F_m ⟶ F_n` is an isomorphism. The declarations are owned by the shared mathematical library.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open Functor

noncomputable section

universe u v w

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable (K : SimplicialObject (FormalCoproduct.{w} C))
variable (A : Type (max w u v + 1)) [Category.{max w u v} A]
variable [HasWeakSheafify J A]

end CategoryTheory.SemiRepresentableFamily
