/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PrincipalCompletion
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SequentialInverseSystem
open CategoryTheory.End.Power CategoryTheory.Linear.PrincipalPower
open CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.FlatPullbackSections

noncomputable section

universe u

/- Lemma 52.3.2 (1): derived sections of the principal-power quotient limit
are identified with principal derived completion. -/

/- Lemma 52.3.2 (2): the cohomology and completion terms form the displayed
commutative diagram in every degree. -/

