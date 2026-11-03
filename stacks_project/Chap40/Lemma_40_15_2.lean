/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.SubsetSections.BaseChange
import StacksCheckRecall

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

/- Lemma 40.15.2: in a cartesian square over a flat map `A ⟶ B`, if `Y` is
quasi-separated and `E` is a nonempty intersection of quasi-compact opens, then the sections
of the restricted structure sheaf on `f ⁻¹' E` are the scalar extension of the sections on
`E`. -/

