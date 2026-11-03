/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Map.ClosedImmersion
public import stacks_project.Chap27.Lemma_27_18_1

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open Scheme.Hom

noncomputable section

universe u

/- Lemma 27.18.3: with two relative projective-spectrum presentations over the same base and a
compatible relative projective-spectrum map, if the maps on nonnegative graded pieces are
epimorphisms in all sufficiently large degrees, then its natural domain is all of the source,
its full-source morphism is a closed immersion, and every full-source integral-twist comparison
is an epimorphism. These twist comparisons need not be isomorphisms in general, even when the
graded-algebra morphism is surjective. -/

