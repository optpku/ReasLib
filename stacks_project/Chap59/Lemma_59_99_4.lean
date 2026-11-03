/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap59.Lemma_59_99_4_Adjunction
import StacksCheckRecall
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale.SmallToBig

noncomputable section

universe u

/- Lemma 59.99.4: for a scheme `S` and `K` in the derived category of abelian
sheaves on the small étale site, the derived adjunction unit
`K ⟶ Rπ_{S,*} (π_S⁻¹ K)` is an isomorphism. -/

