/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Singleton.Over
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Covering
public import ReasLib.CategoryTheory.Sites.MorphismProperty.Covering
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cover-preserving singleton replacements

This file packages the topology-relative condition that a covering morphism of formal coproduct
families induces a covering arrow between their coproduct objects.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open Limits

namespace Limits.FormalCoproduct.CoproductSingleton

variable {C : Type u} [Category.{v} C]

/-- Singleton-coproduct replacement preserves covering morphisms when the induced map between
the two coproduct objects is a covering arrow for `J`. -/
@[stacks 0DB2 "coproduct maps preserve coverings"]
class PreservesCovering (J : GrothendieckTopology C) : Prop where
  /-- A covering formal-coproduct morphism induces a covering arrow on coproducts. -/
  map {K L : FormalCoproduct.{w} C}
    [HasCoproduct K.obj] [HasCoproduct L.obj] (φ : K ⟶ L) :
    SemiRepresentableFamily.covering J φ →
      J.coveringArrows (FormalCoproduct.coproductMap φ)

end Limits.FormalCoproduct.CoproductSingleton

end CategoryTheory
