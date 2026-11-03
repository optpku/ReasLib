/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Limit
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u v

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (D : OrderDual I ⥤ Scheme.{u})
variable [∀ {i j : I} (hij : i ≤ j),
    IsAffineHom (CategoryTheory.OrderDualInverseSystem.transitionMap D hij)]
variable [∀ i : I, CompactSpace (D.obj (OrderDual.toDual i))]
variable [∀ i : I, QuasiSeparatedSpace (D.obj (OrderDual.toDual i))]
variable (c : Cone D)

/- Lemma 59.73.10 (1): constructible sheaves of sets descend through the filtered inverse system
of quasi-compact, quasi-separated schemes with affine transition morphisms. -/

/- Lemma 59.73.10 (2): constructible abelian sheaves descend through the filtered inverse system
of quasi-compact, quasi-separated schemes with affine transition morphisms. -/

/- Lemma 59.73.10 (3): constructible sheaves of modules descend through the filtered inverse system
of quasi-compact, quasi-separated schemes with affine transition morphisms. -/

