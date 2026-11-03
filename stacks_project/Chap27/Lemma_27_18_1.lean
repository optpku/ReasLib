/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Map.Affine

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

/- Lemma 27.18.1: Given two relative projective-spectrum presentations over the same scheme and
a morphism of their graded algebra sheaves, there is a unique relative projective-spectrum map
whose restriction over every affine base open is the absolute projective-spectrum map induced on
sections. -/

