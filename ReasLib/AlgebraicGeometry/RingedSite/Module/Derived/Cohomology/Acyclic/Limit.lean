/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology.Acyclic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Limit.Truncation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Acyclic cohomology sheaves and truncation bounds

This bridge lets the source-facing acyclicity predicate feed the canonical uniform negative
vanishing criterion for derived-limit truncation comparisons.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped RingedSiteCohomology

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleDerived.CohomologySheaves.IsAcyclicOn

variable [UnivLE.{max u v, z}]

end RingedSite.Hom.ModuleDerived.CohomologySheaves.IsAcyclicOn

end
