/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying.Cohomology
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 21.23.2

Derived-limit preservation and the objectwise Milnor row are owned by the reusable
`ModuleSections` API.  The cohomology tower is `ModuleSections.Underlying.cohomologyTower`; no
chapter compatibility alias is needed.
-/

/- Lemma 21.23.2 (1) (0D6K): module-valued derived sections over an object preserve sequential
derived limits. -/

/- Lemma 21.23.2 (2) (0D6K): underlying additive derived sections preserve sequential derived
limits. -/

/- Lemma 21.23.2 (3) (0D6K): objectwise cohomology of a sequential derived limit lies in the
canonical Milnor short exact sequence. -/

#check @CategoryTheory.SequentialInverseSystem.firstDerivedLimit

