/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Dedekind.Fundamental
public import ReasLib.AlgebraicGeometry.ChowGroup.Dedekind.Intersection.Fundamental
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.BivariantClass.Dedekind
open AlgebraicGeometry.ChowGroup.Dedekind
open scoped DirectSum

noncomputable section

universe u

/- Lemma 42.64.2 (1): for a smooth scheme equidimensional of δ-dimension d over
 a dimension-one locally Dedekind base, capping with [X]d is bijective. -/

/- Lemma 42.64.2 (2): under the fundamental-class cap identification, composition
of bivariant classes is the diagonal intersection product. -/

