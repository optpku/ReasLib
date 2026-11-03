/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Yoneda
public import stacks_project.Chap78.Definition_78_19_1_QuotientSheaf
public import stacks_project.Chap97.«97_10_0_2_Presheaf»
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeHom.SheafHom

/-!
# The relative-Hom fppf sheaf

The functor `Mor_B(Z, X)` is an fppf sheaf on `Sch/S`, and morphisms of sheaves
out of an algebraic space `T` correspond to 05Y1 pairs over `T`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat
open StacksProject.Chap97.RelativeHom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeHom

/-- Legacy scheme-test pairs are equivalent to canonical relative-morphism pairs. -/
def HomPair.canonicalEquiv {S : Scheme.{u}} {B : AlgebraicSpace S}
    (Z X : Over B) (U : Over S) : HomPair Z X U ≃ Pair Z.hom X.hom U where
  toFun p := ⟨p.base, p.hom⟩
  invFun p := ⟨p.a, p.b⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

/-- Pairs over a represented scheme correspond to legacy scheme-test pairs. -/
def overEquiv {S : Scheme.{u}} {B : AlgebraicSpace S} (Z X : Over B) (T : Over S) :
    SpacePair Z X (ofOver T) ≃ HomPair Z X T where
  toFun p := ⟨p.base, p.hom⟩
  invFun p := ⟨p.base, p.hom⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

/-- The legacy scheme comparison preserves the base morphism. -/
theorem overEquiv_base {S : Scheme.{u}} {B : AlgebraicSpace S} (Z X : Over B)
    {T : Over S} (p : SpacePair Z X (ofOver T)) :
    (overEquiv Z X T p).base = p.base := rfl

/-- The legacy scheme comparison preserves the morphism over the test scheme. -/
theorem overEquiv_hom {S : Scheme.{u}} {B : AlgebraicSpace S} (Z X : Over B)
    {T : Over S} (p : SpacePair Z X (ofOver T)) :
    (overEquiv Z X T p).hom = p.hom := rfl

end AlgebraicGeometry.AlgebraicSpace.RelativeHom
