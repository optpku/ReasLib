/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Map.Isomorphism

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open Scheme.Hom

noncomputable section

universe u

/- Lemma 27.18.4: with two relative projective-spectrum presentations over the same base and a
compatible relative projective-spectrum map, if the maps on nonnegative graded pieces are
isomorphisms in all sufficiently large degrees, then its natural domain is all of the source,
its full-source morphism is an isomorphism, and every full-source integral-twist comparison is
an isomorphism. -/

