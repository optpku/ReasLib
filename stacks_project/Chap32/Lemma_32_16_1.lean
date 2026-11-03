/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.ValuativeCriterion.DVR.DenseRange
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/-
Lemma 32.16.1: let `f : X ⟶ S` and `h : U ⟶ X` be finite-type morphisms of schemes. If `S` is
locally Noetherian, `f` is separated, `h` has dense range, and every DVR-valuative square over
`f` whose generic arrow factors through `h` admits a lift, then `f` is proper.
-/

