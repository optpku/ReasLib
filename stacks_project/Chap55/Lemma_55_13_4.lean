/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Model.Torsion

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AddSubgroup
open scoped AlgebraicGeometry

universe u

/- Lemma 55.13.4: In Situation 55.9.3, restriction from `X.PicardGroup[h]` to the
Picard group of the reduced special fibre is injective when `h` is invertible in
the residue field. -/

