/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Colimits
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.FintypeCat

/-!
# Geometric fibers of finite étale covers

The forgetful functor views a finite étale cover of `X` as an object of the small
étale site of `X`. Composing with the fiber functor of a geometric point
`Spec K ⟶ X`, for `K` algebraically closed, gives the set-valued functor `fiber`
on finite étale covers.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

/-- The forgetful functor from finite étale schemes over a scheme to étale schemes over it. -/
abbrev toEtale (X : Scheme.{u}) : FiniteEtale X ⥤ X.Etale :=
  MorphismProperty.Over.changeProp X inf_le_right le_rfl

variable {X : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]

/-- The set-valued geometric-fiber functor at a specified geometric point. -/
noncomputable def fiber (point : Spec (.of K) ⟶ X) : FiniteEtale X ⥤ Type u :=
  toEtale X ⋙ (Scheme.pointSmallEtale point).fiber

end AlgebraicGeometry.Scheme.FiniteEtale
