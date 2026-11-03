/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.TorIndependence
public import stacks_project.Chap66.Lemma_66_29_5_Comparison

/-!
# Tor independence of algebraic spaces

Two algebraic spaces over a common algebraic space `B` are Tor independent when their
étale local rings at every pair of compatible geometric points are Tor independent over
the corresponding étale local ring of `B`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace
