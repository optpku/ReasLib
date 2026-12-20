/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Endofunctor.MonadResolution.Realization
public import ReasLib.AlgebraicTopology.SimplexCategory.HomCode
public import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Generator presentations of monad resolutions

Typed simplex generator words evaluate to maps between positive endofunctor iterates. The three
degree-zero relations bundle raw unit and multiplication data into a Mathlib `Monad` and construct
the corresponding source-facing cosimplicial resolution.
-/

@[expose] public section

open CategoryTheory.CosimplicialObject
open CategoryTheory.Functor
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace EndofunctorResolution

namespace cosimplicial

/-- Rewrite a simplex morphism between its canonical skeletal representatives. -/
@[stacks 0G5N "canonical covariant simplex morphism representative"]
def canonicalHom {Δ Δ' : SimplexCategory} (θ : Δ ⟶ Δ') :
    SimplexCategory.mk Δ.len ⟶ SimplexCategory.mk Δ'.len :=
  eqToHom (SimplexCategory.mk_len Δ) ≫ θ ≫
    eqToHom (SimplexCategory.mk_len Δ').symm

/-- Evaluate a simplex generator code by inserting the specified unit-like and
multiplication-like transformations. -/
@[stacks 0G5N "cosimplicial generator-code evaluation"]
def evalCode {Y : C ⥤ C} (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y) :
    {m n : ℕ} → SimplexCategory.HomCode m n → (Y ⁺⦋m⦌ ⟶ Y ⁺⦋n⦌)
  | _, _, .id _ => 𝟙 _
  | _, _, .face i code => evalCode d s code ≫ IteratedEndofunctor.coface d _ i
  | _, _, .degeneracy i code =>
      IteratedEndofunctor.codegeneracy s _ i ≫ evalCode d s code

/-- The computational action of the iterated-endofunctor cosimplicial resolution on a simplex
morphism. -/
@[stacks 0G5N "iterated-endofunctor cosimplicial resolution map"]
noncomputable def map {Y : C ⥤ C}
    (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y) {Δ Δ' : SimplexCategory} (θ : Δ ⟶ Δ') :
    Y ⁺⦋Δ.len⦌ ⟶ Y ⁺⦋Δ'.len⦌ :=
  evalCode d s
    (SimplexCategory.HomCode.ofHom Δ.len Δ'.len (canonicalHom θ))

end cosimplicial

namespace toMonad

variable {Y : C ⥤ C} (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
variable
  (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
    IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
  (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
    IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
  (hσσ : IteratedEndofunctor.codegeneracy s 1 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 =
    IteratedEndofunctor.codegeneracy s 1 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0)

end toMonad

namespace CosimplicialRealization

end CosimplicialRealization

end EndofunctorResolution

end CategoryTheory
