/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Birational.Birational

/-!
# Birationality via Open Subschemes

This file characterizes birationality of irreducible schemes by isomorphic
nonempty open subschemes, both absolutely and over a base scheme.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

/-- Two schemes have isomorphic nonempty open subschemes if each contains a nonempty open whose
associated scheme is isomorphic to that of the other. -/
def HasIsomorphicNonemptyOpenSubschemes (X Y : Scheme) : Prop :=
  ∃ U : X.Opens, ∃ V : Y.Opens,
    Nonempty U ∧ Nonempty V ∧ IsIsomorphic U.toScheme V.toScheme

/-- Two schemes over `S` have isomorphic nonempty open subschemes over `S` if their structure maps
restrict to isomorphic objects of `Over S` on some nonempty opens. -/
def HasIsomorphicNonemptyOpenSubschemesOver
    (S X Y : Scheme) [X.Over S] [Y.Over S] : Prop :=
  ∃ U : X.Opens, ∃ V : Y.Opens,
    Nonempty U ∧ Nonempty V ∧
      IsIsomorphic (Over.mk (U.ι ≫ (X ↘ S))) (Over.mk (V.ι ≫ (Y ↘ S)))

namespace Scheme

end Scheme

end AlgebraicGeometry
