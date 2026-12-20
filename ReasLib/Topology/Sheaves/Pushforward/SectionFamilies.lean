/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sheaves.Functors

/-!
# Section families for sheaf pushforward morphisms

Mathlib's `TopCat.Sheaf.pushforward` and its pullback-pushforward adjunction are the canonical
owners of pushforward morphisms. This module provides the complementary sectionwise presentation:
a morphism `𝒢 ⟶ f_*ℱ` is equivalently a family of maps `𝒢(V) ⟶ ℱ(U)` for every
`U ⊆ f⁻¹(V)`, compatible with restriction in both opens. It is useful when a construction is
given on explicitly chosen opens rather than as a natural transformation.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe w v u

namespace TopCat.Presheaf

/-- A collection of maps `G(V) ⟶ F(U)` for opens `U ⊆ f⁻¹(V)`, compatible with restriction maps
in both open-set variables.  This is the presheaf-level data underlying a map into a pushforward.
-/
structure PushforwardHomFamily {X Y : TopCat.{w}} (f : X ⟶ Y)
    {C : Type u} [Category.{v} C] (G : Y.Presheaf C) (F : X.Presheaf C) where
  /-- The map attached to opens `U`, `V` with `U ⊆ f⁻¹(V)`. -/
  app (U : Opens X) (V : Opens Y) (h : U ≤ (Opens.map f).obj V) :
    G.obj (op V) ⟶ F.obj (op U)
  /-- Compatibility with restriction in the source space of `f`. -/
  source_naturality {U U' : Opens X} {V : Opens Y} (i : U' ⟶ U)
      (h : U ≤ (Opens.map f).obj V) :
    CommSq (app U V h) (𝟙 _) (F.map i.op) (app U' V (i.le.trans h))
  /-- Compatibility with restriction in the target space of `f`. -/
  target_naturality {U : Opens X} {V V' : Opens Y} (j : V ⟶ V')
      (h : U ≤ (Opens.map f).obj V) :
    CommSq (G.map j.op) (app U V' (h.trans ((Opens.map f).map j).le))
      (app U V h) (𝟙 _)

namespace PushforwardHomFamily

variable {X Y : TopCat.{w}} {f : X ⟶ Y}
variable {C : Type u} [Category.{v} C]
variable {G G' : Y.Presheaf C} {F F' : X.Presheaf C}

/-- The component family determined by a presheaf morphism `G ⟶ f_*F`. -/
def ofHomApp (ξ : G ⟶ (pushforward C f).obj F) (U : Opens X) (V : Opens Y)
    (h : U ≤ (Opens.map f).obj V) : G.obj (op V) ⟶ F.obj (op U) :=
  ξ.app (op V) ≫ F.map (homOfLE h).op

end PushforwardHomFamily

end TopCat.Presheaf

namespace TopCat.Sheaf

/-- The sheaf-facing view of `Presheaf.PushforwardHomFamily`.  The compatibility data itself is
presheaf-level; sheafhood is needed only to package its associated morphism as a sheaf morphism.
-/
abbrev ContinuousMapSheafMapFamily {X Y : TopCat.{w}} (f : X ⟶ Y)
    {C : Type u} [Category.{v} C] (𝒢 : Y.Sheaf C) (ℱ : X.Sheaf C) :=
  TopCat.Presheaf.PushforwardHomFamily f 𝒢.presheaf ℱ.presheaf

namespace ContinuousMapSheafMapFamily

variable {X Y : TopCat.{w}} {f : X ⟶ Y}
variable {C : Type u} [Category.{v} C]
variable {𝒢 𝒢' : Y.Sheaf C} {ℱ ℱ' : X.Sheaf C}

/-- The component family determined by a morphism `𝒢 ⟶ f_*ℱ`. -/
def ofHomApp (ξ : 𝒢 ⟶ (pushforward C f).obj ℱ) (U : Opens X) (V : Opens Y)
    (h : U ≤ (Opens.map f).obj V) : 𝒢.presheaf.obj (op V) ⟶ ℱ.presheaf.obj (op U) :=
  TopCat.Presheaf.PushforwardHomFamily.ofHomApp ξ.1 U V h

/- Proof strategy: unfold `ofHomApp`, reassociate the two restriction maps in `ℱ`, and use
`Functor.map_comp` for the composite inclusion `U' ⟶ U ⟶ f⁻¹(V)`. -/

/- Proof strategy: apply the naturality square of `ξ.1` at `j.op`, then postcompose with the
restriction from `f⁻¹(V)` to `U`; identify the composite restriction using `Functor.map_comp`. -/

/- Proof strategy: first use `η.target_naturality` with `U = f⁻¹(V')`, then use
`η.source_naturality` for the inclusion `f⁻¹(V) ⟶ f⁻¹(V')`; the pushforward restriction map is
definitionally the corresponding restriction map of `ℱ`. -/

/- Proof strategy: use `ObjectProperty.hom_ext`, evaluate at each open `V`, unfold `toHom`,
`ofHom`, and `ofHomApp`, and simplify the restriction along the identity inclusion. -/

/- Proof strategy: extensionality reduces the equality to each `app U V h`; unfold the conversions
and apply `CommSq.w (η.source_naturality (homOfLE h) le_rfl)`. -/

/- Proof strategy: unfold `homEquiv`, `ofHom`, and `ofHomApp`; composition of sheaf morphisms is
componentwise, so the result follows by associativity. -/

/- Proof strategy: unfold `homEquiv`, `ofHom`, and `ofHomApp`; use the naturality of `β.1` for
`(homOfLE h).op` to commute postcomposition past the restriction map. -/

end ContinuousMapSheafMapFamily

end TopCat.Sheaf
