/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.CategoryTheory.Sites.Precoverage.CoverLifting
public import ReasLib.CategoryTheory.Sites.PrecoverageSite

/-!
# Identity-degree fiber site of a Grothendieck construction

Given `F : B ⥤ Cat` with a fiberwise precoverage, the Grothendieck construction carries the
precoverage whose covering families are identity-degree lifts of fiber coverings.
-/

@[expose] public section

universe uB vB u v

open CategoryTheory

namespace CategoryTheory.Grothendieck

variable {B : Type uB} [Category.{vB} B]

/-- A `Cat`-valued diagram whose fibers are sites and whose structure maps have selected-cover
lifts (property `P`). -/
class IsFiberwiseSite (F : B ⥤ Cat.{v, u}) (J : ∀ b, Precoverage (F.obj b)) : Prop where
  /-- Each fiber precoverage is a site. -/
  isSite : ∀ b, (J b).IsSite
  /-- Every structure map has property `P`: selected covers lift along maps from image objects. -/
  hasCoverLifts :
    ∀ {b c : B} (f : b ⟶ c),
      Functor.Precoverage.HasCoverLifts (F.map f).toFunctor (J b) (J c)

attribute [instance] IsFiberwiseSite.isSite IsFiberwiseSite.hasCoverLifts

section FiberPrecoverage

variable (F : B ⥤ Cat.{v, u})

/-- The identity-degree covering family `{(id, f i)}` on an object of `Grothendieck F`. -/
def ofFiber (X : Grothendieck F) {I : Type (max u v)} (U : I → F.obj X.base)
    (f : ∀ i, U i ⟶ X.fiber) : Presieve X :=
  Presieve.ofArrows (fun i ↦ (ι F X.base).obj (U i)) (fun i ↦ (ι F X.base).map (f i))

variable (J : ∀ b, Precoverage (F.obj b))

/-- The precoverage on `Grothendieck F` whose covering families are identity-degree lifts of fiber
coverings. -/
def precoverage : Precoverage (Grothendieck F) where
  coverings X :=
    { R |
        ∃ (I : Type (max u v)) (U : I → F.obj X.base) (f : ∀ i, U i ⟶ X.fiber),
          R = ofFiber F X U f ∧ Presieve.ofArrows U f ∈ J X.base X.fiber }

end FiberPrecoverage

section Simplicial

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))

end Simplicial

end CategoryTheory.Grothendieck
