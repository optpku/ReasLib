/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Derived.Adjunction
import StacksCheckRecall
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

noncomputable section

universe u

/- Lemma 84.5.5: for a scheme `S` and an algebraic space `X` over `S`, and for
`K` in the derived category of abelian sheaves on `X_étale`, the derived
adjunction unit `K ⟶ Rπ_{X,*} (π_X⁻¹ K)` is an isomorphism, where this unit is
`(etalePiDerivedAdjunction X).unit.app K` and `π_X` is the morphism of topoi
`Sh((Spaces/X)_étale) ⟶ Sh(X_étale)`. -/

