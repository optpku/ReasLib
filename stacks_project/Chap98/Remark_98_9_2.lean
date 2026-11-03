/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.Predeformation
import StacksCheckRecall

/-!
# Formal objects in the residue-point predeformation category

A formal object over a locally Noetherian scheme determines a formal object of
its residue-point predeformation category with the same base and stages.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

/- Remark 98.9.2: a formal object of a category fibred in groupoids over `S`
defines a formal object of the predeformation category at its residue object.
Stage `n` below is the source stage `ξ_{n+1}`, and stage zero is `x₀ = ξ₁`. -/

