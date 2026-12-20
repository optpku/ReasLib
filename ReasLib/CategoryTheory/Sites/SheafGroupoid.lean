/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.CategoryTheory.Sites.Topos.Continuous

/-!
# Internal groupoids in sheaves

An internal groupoid over a sheaf has its objects, arrows, and operations in the
slice over that sheaf. Its sections form an explicit presheaf of groupoids.
-/

@[expose] public section

noncomputable section

universe u v a u' v'

namespace CategoryTheory

open Limits Opposite

namespace SheafGroupoid

/-- The endpoint, unit, inverse, and associativity equations for internal groupoid
operations in a category with pullbacks. The generalized-arrow equations express
the unit, inverse, and associativity diagrams without choosing iterated pullbacks. -/
def Laws {E : Type u} [Category.{v} E] [HasPullbacks E]
    {U R : E} (s t : R ⟶ U) (e : U ⟶ R) (i : R ⟶ R)
    (c : pullback t s ⟶ R) : Prop :=
  (e ≫ s = 𝟙 U) ∧ (e ≫ t = 𝟙 U) ∧
  (i ≫ s = t) ∧ (i ≫ t = s) ∧
  (c ≫ s = pullback.fst t s ≫ s) ∧
  (c ≫ t = pullback.snd t s ≫ t) ∧
  (∀ (X : E) (r : X ⟶ R) (h : (r ≫ s ≫ e) ≫ t = r ≫ s),
    pullback.lift (r ≫ s ≫ e) r h ≫ c = r) ∧
  (∀ (X : E) (r : X ⟶ R) (h : r ≫ t = (r ≫ t ≫ e) ≫ s),
    pullback.lift r (r ≫ t ≫ e) h ≫ c = r) ∧
  (∀ (X : E) (r : X ⟶ R) (h : r ≫ t = (r ≫ i) ≫ s),
    pullback.lift r (r ≫ i) h ≫ c = r ≫ s ≫ e) ∧
  (∀ (X : E) (r : X ⟶ R) (h : (r ≫ i) ≫ t = r ≫ s),
    pullback.lift (r ≫ i) r h ≫ c = r ≫ t ≫ e) ∧
  (∀ (X : E) (r₁ r₂ r₃ : X ⟶ R)
      (h₁₂ : r₁ ≫ t = r₂ ≫ s) (h₂₃ : r₂ ≫ t = r₃ ≫ s)
      (hL : (pullback.lift r₁ r₂ h₁₂ ≫ c) ≫ t = r₃ ≫ s)
      (hR : r₁ ≫ t = (pullback.lift r₂ r₃ h₂₃ ≫ c) ≫ s),
    pullback.lift (pullback.lift r₁ r₂ h₁₂ ≫ c) r₃ hL ≫ c =
      pullback.lift r₁ (pullback.lift r₂ r₃ h₂₃ ≫ c) hR ≫ c)

end SheafGroupoid

/-- An internal groupoid in sheaves over a fixed base sheaf, with explicit
object and arrow sheaves, operations over the base, and all groupoid laws. -/
structure SheafGroupoid {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (B : Sheaf J (Type a))
    [HasPullbacks (Sheaf J (Type a))] where
  /-- The object sheaf over the base. -/
  U : Over B
  /-- The arrow sheaf over the base. -/
  R : Over B
  /-- The source morphism over the base. -/
  s : R ⟶ U
  /-- The target morphism over the base. -/
  t : R ⟶ U
  /-- The identity morphism over the base. -/
  e : U ⟶ R
  /-- The inversion morphism over the base. -/
  i : R ⟶ R
  /-- Composition of an arrow followed by an arrow with matching source. -/
  c : pullback t s ⟶ R
  /-- The operations satisfy the internal groupoid equations. -/
  laws : SheafGroupoid.Laws s t e i c

namespace SheafGroupoid

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {B : Sheaf J (Type a)} [HasPullbacks (Sheaf J (Type a))]

/-- Evaluation of an object over a sheaf at an object of the site. -/
abbrev evaluation (B : Sheaf J (Type a)) (T : C) : Over B ⥤ Type a :=
  Over.forget B ⋙ sheafToPresheaf J (Type a) ⋙
    (CategoryTheory.evaluation Cᵒᵖ (Type a)).obj (op T)

/-- An arrow between two sections is an arrow section with those endpoints. -/
structure PointHom (G : SheafGroupoid J B) {T : C}
    (x y : G.U.left.obj.obj (op T)) where
  /-- The underlying section of the arrow sheaf. -/
  arrow : G.R.left.obj.obj (op T)
  /-- The section has the specified source. -/
  source : G.s.left.hom.app (op T) arrow = x
  /-- The section has the specified target. -/
  target : G.t.left.hom.app (op T) arrow = y

namespace PointHom

variable {G : SheafGroupoid J B} {T T' : C}
variable {x y z : G.U.left.obj.obj (op T)}

private theorem hext {x' y' : G.U.left.obj.obj (op T)}
    (f : PointHom G x y) (g : PointHom G x' y')
    (hx : x = x') (hy : y = y') (h : f.arrow = g.arrow) : HEq f g := by
  cases hx
  cases hy
  cases f
  cases g
  cases h
  rfl

end PointHom

section Map

variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
variable (F : Sheaf J (Type a) ⥤ Sheaf K (Type a))
variable [PreservesFiniteLimits F] [HasPullbacks (Sheaf K (Type a))]

end Map

end SheafGroupoid

end CategoryTheory
