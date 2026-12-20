/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import ReasLib.CategoryTheory.Sites.Derived.Sections

/-!
# Global sections on the small pro-étale site

The identity object of `X.ProEt` and the derived global sections functor
`RΓ(X, -)` on abelian sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry AlgebraicGeometry.Scheme
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

/-- The identity object of the small pro-étale site of a scheme. -/
abbrev globalProEt (X : Scheme.{u}) : X.ProEt :=
  ProEt.mk (𝟙 X)

/-- The identity object of the small pro-étale site is terminal. -/
def globalProEt_isTerminal (X : Scheme.{u}) : IsTerminal (globalProEt X) := by
  letI : MorphismProperty.ContainsIdentities (@WeaklyEtale : MorphismProperty Scheme.{u}) :=
    ⟨fun Y => (inferInstance : WeaklyEtale (𝟙 Y))⟩
  exact MorphismProperty.Over.mkIdTerminal @WeaklyEtale X

end AlgebraicGeometry.Scheme.ProEt
