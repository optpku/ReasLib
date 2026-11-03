/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.NaiveObstruction.VersalAt
import StacksCheckRecall

/-! # Versality and the residue homology of a naive obstruction morphism -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor DerivedCategory
open AlgebraicGeometry.GroupoidsOver

universe u

/- Lemma 98.23.3. An obstruction morphism detecting lifts and matching the
canonical tangent element yields versality from its residue homology criterion;
at a closed finite type point versality also implies the criterion. -/

