/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Realization
public import ReasLib.AlgebraicTopology.SimplexCategory.HomCode
public import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Generator presentations of comonad resolutions

Typed simplex generator words evaluate to maps between positive endofunctor iterates. The three
degree-zero relations bundle raw counit and comultiplication data into a Mathlib `Comonad` and
construct the corresponding source-facing simplicial resolution.
-/

@[expose] public section

open Opposite
open CategoryTheory.SimplicialObject
open CategoryTheory.SimplicialObject.Augmentation
open CategoryTheory.Functor
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe v u v' u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace EndofunctorResolution

namespace simplicial

/-- Evaluate a simplex generator code by inserting the specified counit-like and
comultiplication-like transformations. -/
@[stacks 0G5N "generator-code evaluation"]
def evalCode {Y : C ⥤ C} (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y) :
    {m n : ℕ} → SimplexCategory.HomCode m n → (Y ⁺⦋n⦌ ⟶ Y ⁺⦋m⦌)
  | _, _, .id _ => 𝟙 _
  | _, _, .face i code => IteratedEndofunctor.face d _ i ≫ evalCode d s code
  | _, _, .degeneracy i code => evalCode d s code ≫ IteratedEndofunctor.degeneracy s _ i

/-- The computational action of the iterated-endofunctor resolution on a simplex morphism.
The chosen code is proof-independent; `map.eq_evalCode` gives semantic independence from the
chosen representation under the comonad identities. -/
@[stacks 0G5N "iterated-endofunctor resolution map"]
noncomputable def map {Y : C ⥤ C}
    (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y) {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') :
    Y ⁺⦋Δ.unop.len⦌ ⟶ Y ⁺⦋Δ'.unop.len⦌ :=
  evalCode d s
    (SimplexCategory.HomCode.ofHom Δ'.unop.len Δ.unop.len
      (SimplexCategory.canonicalHom θ))

end simplicial

namespace toComonad

variable {Y : C ⥤ C} (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
variable
  (hσδ₀ : IteratedEndofunctor.degeneracy s 0 0 ≫
    IteratedEndofunctor.face d 0 0 = 𝟙 Y)
  (hσδ₁ : IteratedEndofunctor.degeneracy s 0 0 ≫
    IteratedEndofunctor.face d 0 1 = 𝟙 Y)
  (hσσ : IteratedEndofunctor.degeneracy s 0 0 ≫
      IteratedEndofunctor.degeneracy s 1 0 =
    IteratedEndofunctor.degeneracy s 0 0 ≫
      IteratedEndofunctor.degeneracy s 1 1)

end toComonad

namespace simplicial

end simplicial

namespace Realization

end Realization

end EndofunctorResolution

end CategoryTheory
