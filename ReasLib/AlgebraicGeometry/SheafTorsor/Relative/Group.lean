/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import ReasLib.AlgebraicGeometry.SheafTorsor.Restriction

/-!
# Group objects in the slice of fppf sheaves

A group object of `Sh((Sch/S)_fppf)/ℬ` is an internal group in `Over ℬ`. Fibrewise
sections of `U ×_{b,ℬ} 𝒢` are points of `𝒢` over `V → U` lying over `b|_V`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite CartesianMonoidalCategory
open AlgebraicGeometry.SheafTorsors (inverseImageGrp)
open scoped CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.SheafTorsorsOver

/-- The slice of fppf sheaves over `ℬ` carries its canonical Cartesian monoidal
structure, given by fibre products over `ℬ`. -/
noncomputable instance instCartesianMonoidalCategoryOver
    {S : Scheme.{u}} (ℬ : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    CartesianMonoidalCategory (Over ℬ) :=
  Over.cartesianMonoidalCategory ℬ

variable {S : Scheme.{u}} {ℬ : Sheaf (Scheme.fppfTopology.over S) (Type u)}

/-- The morphism `(Over.map U.hom).obj V ⟶ U` induced by the structure map of `V`. -/
def overMapHom {U : Over S} (V : Over U.left) :
    (Over.map U.hom).obj V ⟶ U :=
  Over.homMk V.hom rfl

/-- The sheaf morphism `y(V) ⟶ ℬ` obtained by restricting the section `b` along
`V → U`. -/
def restrictSection {U : Over S} (b : ℬ.obj.obj (op U)) (V : Over U.left) :
    (Scheme.fppfTopology.over S).yoneda.obj ((Over.map U.hom).obj V) ⟶ ℬ :=
  (Scheme.fppfTopology.over S).yonedaEquiv.symm (ℬ.obj.map (overMapHom V).op b)

/-- Composing `V → U → S` or `V → U → U' → S` yields the same object of `Over S`. -/
def baseOverIso {U U' : Over S} (f : U ⟶ U') (V : Over U.left) :
    (Over.map U.hom).obj V ≅ (Over.map U'.hom).obj ((Over.map f.left).obj V) :=
  Over.isoMk (Iso.refl _)
    ((Category.id_comp _).trans
      ((Category.assoc V.hom f.left U'.hom).trans
        (congrArg (fun t ↦ V.hom ≫ t) (Over.w f))))

variable (𝒢 : Grp (Over ℬ))

/-- A scheme-valued point of `𝒢` over `V → U` lying over the section `b` of `ℬ`. -/
structure FiberPoint {U : Over S} (b : ℬ.obj.obj (op U)) (V : Over U.left) where
  /-- The underlying section of the total sheaf of `𝒢`. -/
  val : 𝒢.X.left.obj.obj (op ((Over.map U.hom).obj V))
  /-- The point lies over `b` restricted to `V`. -/
  over_b :
    𝒢.X.hom.hom.app (op ((Over.map U.hom).obj V)) val =
      ℬ.obj.map (overMapHom V).op b

/-- Transport a fibre point along an equality of sections of `ℬ`. -/
def FiberPoint.transport {U : Over S} {b b' : ℬ.obj.obj (op U)} (h : b = b')
    {V : Over U.left} (x : FiberPoint 𝒢 b V) : FiberPoint 𝒢 b' V :=
  h ▸ x

end AlgebraicGeometry.SheafTorsorsOver
