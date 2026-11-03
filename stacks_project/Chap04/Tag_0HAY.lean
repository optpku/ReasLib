/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Semigroupal.Unit.Coherence
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.SemigroupalCategory

universe v u

variable {C : Type u} [Category.{v} C] [SemigroupalCategory C]

/- The first two entries jointly express source clause (1). Entries (3) and (4)
express source clauses (2) and (3), respectively. The pentagon and triangle in
entries (5) and (6) supply the final coherence assumptions. -/

/- Lemma (0HAY) (1). The chosen multiplication agrees with the reconstructed
left unitor at the unit object. -/

/- Lemma (0HAY) (2). The chosen multiplication agrees with the reconstructed
right unitor at the unit object. -/

/- Lemma (0HAY) (3). Removing the left unit commutes with tensoring on the right,
with the associator making the parenthesization explicit. -/

/- Lemma (0HAY) (4). Removing the right unit commutes with tensoring on the left,
with the associator making the parenthesization explicit. -/

/- Lemma (0HAY) (5). The coherent tensor satisfies the pentagon identity. -/
@[stacks 0HAY] #check (CategoryTheory.SemigroupalCategory.pentagonIdentity :
  ∀ W X Y Z : C,
    tensor.map ⟨(associator W X Y).hom, 𝟙 Z⟩ ≫
        (associator W (tensor.obj (X, Y)) Z).hom ≫
        tensor.map ⟨𝟙 W, (associator X Y Z).hom⟩ =
      (associator (tensor.obj (W, X)) Y Z).hom ≫
        (associator W X (tensor.obj (Y, Z))).hom)

/- Lemma (0HAY) (6). The reconstructed unitors satisfy the triangle identity. -/

