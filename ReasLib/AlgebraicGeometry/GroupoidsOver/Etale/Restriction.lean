/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.CategoryTheory.Fibered.Cleavage.SliceSection
public import ReasLib.CategoryTheory.Presheaf.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic

/-!
# Small-étale evaluation of a groupoid fibration

An object `x` of a category fibred in groupoids over `(Sch/S)_fppf` determines
cartesian lifts of étale neighborhoods of `U = p(x)`. Precomposition with this
evaluation functor restricts a presheaf on the total category to the small étale
site of `U`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor

noncomputable section

universe u a b

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}

/-- The object of `Over (p(x))` associated to an étale neighborhood of
`U = (X.p.obj x).left`. -/
def etaleOver (x : X.total) (V' : (X.p.obj x).left.Etale) :
    Over (X.p.obj x) :=
  (Over.iteratedSliceBackward (X.p.obj x)).obj
    ((Scheme.Etale.forget (X.p.obj x).left).obj V')

end AlgebraicGeometry.GroupoidsOver
