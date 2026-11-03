/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Kunneth
import StacksCheckRecall

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open CategoryTheory.Sheaf CategoryTheory.DerivedCategory Opposite

universe u

/- Lemma 59.97.9: over a separably closed field, the étale Künneth formula holds for
arbitrary unbounded `ZMod n` complexes on finite-type schemes when `n` is positive and invertible. -/

