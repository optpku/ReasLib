/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Cohomology.ProperFieldExtension
import StacksCheckRecall

/-!
# Lemma 84.4.9

Restriction of étale cohomology of a torsion abelian sheaf on a proper algebraic
space over a separably closed field remains an isomorphism after any extension of
separably closed fields.
-/

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `Functor.rightDerived` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `etaleCohomologyRestrict`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Lemma 84.4.9: étale cohomology of a proper algebraic space with torsion
abelian coefficients is invariant under extension of separably closed fields. -/

