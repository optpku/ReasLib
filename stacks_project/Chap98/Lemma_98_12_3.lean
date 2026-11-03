/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt.Completion
import StacksCheckRecall

/-! # Versality at a finite type point and its completed-stalk formal object -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor IsLocalRing
open AlgebraicGeometry.GroupoidsOver
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 98.12.3: an object is versal at a finite type point if and only if
its associated formal object over the completed stalk is versal. -/

