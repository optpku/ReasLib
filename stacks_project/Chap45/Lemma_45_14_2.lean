/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.CycleClass.OperationalChow
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u v w x z q

/- Lemma 45.14.2: data (D0), (D1), and (D2') satisfying (A1)-(A4) determine a
unique pullback-compatible graded cycle-class ring homomorphism from canonical
operational Chow cohomology, carrying the canonical Chow Chern character to the
cohomological Chern character. -/

