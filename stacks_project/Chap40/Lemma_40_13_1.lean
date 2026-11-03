/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.EtaleNeighborhood
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom.FiniteType

universe u

/- Lemma 40.13.1: a pointed groupoid scheme satisfying the stated finiteness,
separatedness, flatness, and presentation hypotheses admits, after an elementary étale
base change, a finite clopen embedded subgroupoid with the prescribed orbit fibres. -/

