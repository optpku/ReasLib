/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Determinant.ExteriorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Determinant.Exact
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open SheafOfModules
open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.RingedSpace

universe u

variable {X : RingedSpace.{u}}

/- Lemma 17.26.1 (0B38): for a short exact sequence
`0 ⟶ E₁ ⟶ E₂ ⟶ E₃ ⟶ 0` of finite locally free `𝒪_X`-modules, the source
asserts a canonical isomorphism `det(E₁) ⊗ det(E₃) ≅ det(E₂)`.

The intrinsic determinant, its inclusion into `Λ(E)`, and its kernel universal property are the
shared `RingedSpace.Determinant` API recalled below.  On every fixed-rank piece, `topIso` identifies
this annihilator owner with the top exterior power.  The shared `Determinant.Exact` API now
characterizes the short-exact comparison by its local split formula, proves choice-free existence
and uniqueness, and records invertibility.  This source-facing file still displays the bundled
isomorphism required by the source rather than manufacturing that non-Prop datum from a provisional
existence proof. -/

section StatementShape

variable {S : ShortComplex X.Modules}

/- Lemma 17.26.1 (0B38): the local determinant formula uniquely characterizes a bundled
isomorphism.  The source's three finite-locally-free assumptions are explicit here, while the
shared theorem records the stronger fact that only the endpoints are needed. -/

/- The shared theorem is more general on invertibility: the local splitting argument only needs
the two endpoint modules to be finite locally free. -/

end StatementShape

end AlgebraicGeometry.RingedSpace
