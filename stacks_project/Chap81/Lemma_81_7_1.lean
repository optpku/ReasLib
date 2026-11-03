/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.AdmissibleSpan.StructureMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pushout.AdmissibleSpan
import StacksCheckRecall

/-!
# Lemma 81.7.1

A scheme-theoretic pushout of an admissible span of schemes over `S` remains a
pushout in algebraic spaces over `S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits
open Scheme.Pushout Scheme.Pushout.IsAdmissibleSpan

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 81.7.1: In Situation 37.67.1, let `Y ⨿_Z X` be the pushout in the category of
schemes (Proposition 37.67.3). Then the same square is a pushout in `AlgebraicSpace S`. -/

end AlgebraicGeometry.AlgebraicSpace
