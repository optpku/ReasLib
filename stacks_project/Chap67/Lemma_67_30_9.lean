/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Flat
import StacksCheckRecall

/-!
# Flat morphisms of algebraic spaces via the small étale site

A morphism of algebraic spaces is flat if and only if the associated morphism
of small étale ringed topoi is flat.
-/

open CategoryTheory

universe u

/- Lemma 67.30.9: A morphism of algebraic spaces over a scheme is flat if and
only if its associated morphism of small étale ringed sites is flat. -/

