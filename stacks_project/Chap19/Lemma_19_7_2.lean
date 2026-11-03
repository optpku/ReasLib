/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.AbelianSheaf.TransfiniteInjective
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.AbelianSheaf.InjectiveTower

universe wI w v u

variable {C : Type u} [Category.{v} C] (K : GrothendieckTopology C)
variable [HasWeakSheafify K AddCommGrpCat.{max u v}]
variable [UnivLE.{w, max u v}]
variable {I : Type wI} [Small.{w} I]

/- Lemma 19.7.2: one ordinal works uniformly for a small family of abelian sheaves. Every map
into the top stage factors through a stage strictly below it in the same bounded tower. -/

/- Applying the uniform bound returns a factorization object with an explicit earlier stage,
map, and factorization equation. -/

/- Downstream composable form of Lemmas 19.7.2 and 19.7.1: a bound supplies a factorization and
a successor lift across any monomorphism; `Factorization.top` then supplies the equation back to
the same top map. -/

