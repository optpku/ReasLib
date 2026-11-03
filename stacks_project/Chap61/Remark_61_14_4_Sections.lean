/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.DerivedSections

/-!
# Global sections on the small pro-étale site

The identity object of `X.ProEt` and the derived global sections functor
`RΓ(X, -)` on abelian sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.ProEt
open ComplexShape

universe u

#check (AlgebraicGeometry.Scheme.ProEt.globalProEt : (X : Scheme.{u}) → X.ProEt)

#check (AlgebraicGeometry.Scheme.ProEt.globalProEt_isTerminal :
  (X : Scheme.{u}) → IsTerminal (globalProEt X))

