/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Abelian/DeltaFunctor/Effaceable.lean
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Universal.Desc

/-! # Canonical isomorphisms of universal delta functors -/

@[expose] public section

universe v v' u u'

namespace CategoryTheory.CohomologicalDeltaFunctor

open Limits

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
  [Preadditive A] [Preadditive B]

namespace IsUniversal

variable {F G : CohomologicalDeltaFunctor A B} [F.IsUniversal]

/-- Stacks 010U, uniqueness: an isomorphism of universal δ-functors is determined by its
degree-zero component. -/
@[stacks 010U "the isomorphism is unique: it is determined by its degree-zero component"]
lemma iso_ext {α β : F ≅ G} (h : α.hom.app 0 = β.hom.app 0) : α = β :=
  Iso.ext (hom_ext_zero F h)

variable [G.IsUniversal]

/-- Stacks 010U: two universal δ-functors with isomorphic degree-zero parts are isomorphic as
δ-functors, by the isomorphism extending the given one. -/
@[stacks 010U "universal δ-functors with the same `F⁰` are isomorphic, extending `F⁰ ≅ G⁰`"]
noncomputable def isoOfIso (e : (F.F 0).obj ≅ (G.F 0).obj) : F ≅ G where
  hom := desc e.hom
  inv := desc e.inv
  hom_inv_id := hom_ext_zero F (by simp)
  inv_hom_id := hom_ext_zero G (by simp)

@[simp]
lemma isoOfIso_hom_app_zero (e : (F.F 0).obj ≅ (G.F 0).obj) : (isoOfIso e).hom.app 0 = e.hom :=
  desc_app_zero F e.hom

@[simp]
lemma isoOfIso_inv_app_zero (e : (F.F 0).obj ≅ (G.F 0).obj) : (isoOfIso e).inv.app 0 = e.inv :=
  desc_app_zero G e.inv

end IsUniversal

end CategoryTheory.CohomologicalDeltaFunctor
