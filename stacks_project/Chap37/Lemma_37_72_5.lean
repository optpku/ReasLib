/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.ContractionNeighborhood
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 37.72.5: the special-fibre hypotheses for a proper morphism in a
commutative triangle give one open neighbourhood of `Yₛ` on which flatness,
dimension at most one, degree-one vanishing, and structure-sheaf surjectivity
hold, with the latter three properties preserved by arbitrary base change. -/

