/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.NaiveObstruction.OpennessOfVersality
import StacksCheckRecall

/-! # Openness of versality from a naive obstruction morphism -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor DerivedCategory
open AlgebraicGeometry.GroupoidsOver TopologicalSpace

universe u

/- Lemma 98.23.4. A naive obstruction morphism detecting lifts, matching the
canonical tangent element, and having finite cohomology makes versality at a
closed point spread to every finite type point of an open neighbourhood. -/

