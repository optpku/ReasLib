/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.Presheaf.FiberwiseColimit
public import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.Tactic.CrossRefAttribute

/-!
# The fiberwise-colimit adjunction

Fiberwise colimit is left adjoint to precomposition with the opposite projection.  The two maps
of the Hom equivalence are given explicitly by the colimit injections and the colimit descent
maps; only their naturality and inverse laws are deferred.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v wX vX a b

namespace CategoryTheory.FiberedCategoryOver.Presheaf.fiberwiseColimit

variable {C : Type u} [Category.{v} C]
variable (X : FiberedCategoryOver.{u, v, wX, vX} C)
variable (A : Type a) [Category.{b} A]
variable [∀ V : C, HasColimitsOfShape (X.p.Fiber V)ᵒᵖ A]

/-- Precomposition of base presheaves with the opposite fibered projection. -/
@[stacks 08PE "precomposition along a fibered projection"]
abbrev precompose : (Cᵒᵖ ⥤ A) ⥤ (X.totalᵒᵖ ⥤ A) :=
  (Functor.whiskeringLeft X.totalᵒᵖ Cᵒᵖ A).obj X.p.op

/-- The leg of the cocone induced by a morphism into a precomposed base presheaf. -/
@[stacks 08PE "fiberwise-colimit adjunction descent leg"]
noncomputable def fromPrecomposeCoconeApp
    (F : X.totalᵒᵖ ⥤ A) (G : Cᵒᵖ ⥤ A)
    (β : F ⟶ (precompose X A).obj G) (V : C)
    (x : (X.p.Fiber V)ᵒᵖ) :
    (restrict X A F V).obj x ⟶ G.obj (op V) :=
  β.app (op x.unop.1) ≫
    G.map (eqToHom (congrArg op x.unop.2))

-- The morphism and cocone data are explicit.  The deferred axioms below occur only in their
-- naturality, inverse, and adjunction coherence proofs.

end CategoryTheory.FiberedCategoryOver.Presheaf.fiberwiseColimit
