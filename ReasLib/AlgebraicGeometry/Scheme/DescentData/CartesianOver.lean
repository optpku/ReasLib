/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import ReasLib.AlgebraicGeometry.SimplicialScheme.CechNerve
public import ReasLib.AlgebraicTopology.Cech.Nerve.LowDegree
public import ReasLib.AlgebraicTopology.SimplicialObject.CartesianOver

/-!
# Descent data from a cartesian morphism over a Čech nerve

A cartesian morphism `π : Y ⟶ (X/S)_•` determines `V = Y _⦋0⦌` as a scheme over `X`
and comparison isomorphisms `Y _⦋1⦌ ≅ V ×_S X` and `Y _⦋1⦌ ≅ X ×_S V`, hence an
isomorphism `φ : V ×_S X ≅ X ×_S V` over `X ×_S X`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped Simplicial
open CategoryTheory.SimplicialObject CategoryTheory.Arrow

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.DescentData

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable {Y : SimplicialObject Scheme.{u}} (π : Y ⟶ f.simplicialScheme)

/-- Reidentify `Over.pullback` along an equality of base morphisms. -/
def recodePullback {A B : Scheme.{u}} {g h : A ⟶ B} (e : g = h) :
    Over.pullback g ≅ Over.pullback h :=
  eqToIso (congrArg (fun t ↦ Over.pullback t) e)

end AlgebraicGeometry.Scheme.DescentData
