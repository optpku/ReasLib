/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.Topology.Sheaves.Basis.Basic
public import ReasLib.Topology.Sheaves.Pushforward.SectionFamilies

/-!
# Two-basis section families for sheaf pushforward morphisms

This module contains the coefficient-category-independent data of a sectionwise presentation of a
morphism into a sheaf pushforward. A family is indexed by independently chosen bases in the source
and target spaces and records maps on every pair `U ⊆ f⁻¹(V)`, together with both restriction
compatibilities. Algebraic hypotheses are deliberately absent here; the corresponding extension
theorem is owned by `Basis.Algebraic.SectionFamilies`.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace

universe w v u

variable {C : Type u} [Category.{v} C]
variable {X Y : TopCat.{w}} (f : X ⟶ Y)
variable (BX : Set (Opens X)) (BY : Set (Opens Y))
variable (G : (Opens Y)ᵒᵖ ⥤ C) (F : (Opens X)ᵒᵖ ⥤ C)

namespace TopCat.Presheaf

/-- A family of morphisms from sections of `G` on basis opens of `Y` to sections of `F` on
basis opens of `X` mapping into them, compatible with restriction in both variables. -/
structure BasisPushforwardHomFamily where
  /-- The section morphism associated to `U ⊆ f⁻¹(V)`. -/
  app (U : BasisOpen BX) (V : BasisOpen BY) (h : U.obj ≤ (Opens.map f).obj V.obj) :
    G.obj (op V.obj) ⟶ F.obj (op U.obj)
  /-- Compatibility with restriction between basis opens of `X`. -/
  source_naturality {U U' : BasisOpen BX} (i : U' ⟶ U) {V : BasisOpen BY}
      (h : U.obj ≤ (Opens.map f).obj V.obj) :
    app U V h ≫ F.map i.hom.op = app U' V (i.hom.le.trans h)
  /-- Compatibility with restriction between basis opens of `Y`. -/
  target_naturality {U : BasisOpen BX} {V V' : BasisOpen BY} (j : V ⟶ V')
      (h : U.obj ≤ (Opens.map f).obj V.obj) :
    G.map j.hom.op ≫ app U V h =
      app U V' (h.trans ((Opens.map f).map j.hom).le)

namespace BasisPushforwardHomFamily

end BasisPushforwardHomFamily

end TopCat.Presheaf
