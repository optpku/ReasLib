/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Presentation.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.Exactness
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.FppfTensor
import StacksCheckRecall

/-! # Quasi-coherent modules on algebraic stacks -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
  CategoryTheory.Limits CategoryTheory.ObjectProperty AlgebraicGeometry.GroupoidsOver

universe u

/- Lemma 96.15.1 (1): canonical descent to equivariant modules on any presentation. -/

/- Lemma 96.15.1 (2): the quasi-coherent module category is abelian. -/

/- Lemma 96.15.1 (3): the inclusion is right exact. -/

/- Lemma 96.15.1 (3): the inclusion is not exact in general, already over Spec Z. -/

/- Lemma 96.15.1 (4): all universe-compatible colimits exist. -/

/- Lemma 96.15.1 (4): inclusion preserves the universe-compatible colimits. -/

section ColimitComparison

variable {S : Scheme.{u}} {X : GroupoidsOver S} {J : Type u} [Category.{u} J]

/- Lemma 96.15.1 (4): the canonical inclusion comparison identifies the colimits. -/

end ColimitComparison

/- Lemma 96.15.1 (5): the ambient tensor is quasi-coherent. -/

/- Lemma 96.15.1 (5): the quasi-coherent tensor has the prescribed ambient module. -/

/- Lemma 96.15.1 (5): the ambient tensor comparison is invertible. -/

/- Lemma 96.15.1 (6): internal Hom from a finite locally free module is quasi-coherent. -/

/- Lemma 96.15.1 (7): quasi-coherent modules are closed under ambient extensions. -/

/- Lemma 96.15.1 (7): a short exact sequence with quasi-coherent outer terms has quasi-coherent middle term. -/

