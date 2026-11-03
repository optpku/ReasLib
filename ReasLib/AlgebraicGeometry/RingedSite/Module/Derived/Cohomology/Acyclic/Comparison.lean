/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology.Acyclic.Limit
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying.Cohomology
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Truncation.Degeneration
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hypercohomology from acyclic cohomology sheaves

This final leaf combines the objectwise acyclicity predicates with the lower-truncation limit
criterion and the reusable single-column degeneration theorem.  Keeping those imports here makes
the convergence input for an unbounded derived module visible without burdening predicate-only
consumers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped RingedSiteCohomology

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleDerived.CohomologySheaves

variable [UnivLE.{max u v, z}]

end RingedSite.Hom.ModuleDerived.CohomologySheaves

end
