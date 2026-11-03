/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology.Acyclic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying
public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Basiswise hypotheses for derived module towers

The predicates in this file are hypotheses about a tower, rather than conclusions tied to a
particular Stacks chapter.  The acyclicity predicate is indexed by an arbitrary category of
stages; the `R¹ lim` predicate is specialized to the sequential inverse systems for which the
Milnor model is available.
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleDerived.Limit

/- The objectwise acyclicity condition is independent of the choice of an inverse-system index.
   Keeping the index abstract makes the same owner usable for filtered and finite-stage towers. -/

/- The first-derived-limit condition is deliberately stated on the canonical underlying additive
   sections functor, not on the chapter compatibility alias. -/

end RingedSite.Hom.ModuleDerived.Limit

end
