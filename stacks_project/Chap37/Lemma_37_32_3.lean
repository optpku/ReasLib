/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.LinearSystem.Bertini
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

/- Lemma 37.32.3: if a finite-type geometrically irreducible scheme has three members of a
linear system whose second and third meet in a codimension-two component not contained in the
first, and every component of the base locus has codimension at least two, then a general member
of the linear system is geometrically irreducible. -/

