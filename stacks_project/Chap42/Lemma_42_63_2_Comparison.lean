/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Dedekind

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Dedekind

/- The compatibility surface used by the next source-facing lemma. -/
#check (baseMap : {S : Scheme.{u}} → (X : Over S) → X ⟶ Over.mk (𝟙 S))

#check (productIsPullback :
  {S : Scheme.{u}} → (X : Over S) → {Y : Over S} →
    (g : Y ⟶ Over.mk (𝟙 S)) →
    IsPullback ((Limits.prod.fst : X ⨯ Y ⟶ X).left)
      ((Limits.prod.snd : X ⨯ Y ⟶ Y).left) (baseMap X).left g.left)

end AlgebraicGeometry.BivariantClass.Dedekind
