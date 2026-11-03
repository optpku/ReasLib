/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Acyclic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.Cohomology.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology sheaves of basiswise-acyclic derived limits

The two tower abbreviations below are the canonical sheaf-valued and section-valued views of a
sequential system.  The comparison theorem keeps the basiswise acyclicity and `R¹ lim` hypotheses
separate, so either condition can be reused by another limit argument.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Cohomology

variable {X : RingedSpace.{u}}

namespace Comparison

end Comparison

end AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Cohomology

end
