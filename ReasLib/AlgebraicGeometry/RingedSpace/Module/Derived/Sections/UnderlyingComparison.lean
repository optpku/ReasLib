/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.UnderlyingSectionsComparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Underlying-additive derived sections

This facade exposes the concrete natural isomorphism already owned by the opens-ringed-site layer.
The source-facing `isomorphic` bridge keeps the cochain-derived RingedSpace notation available,
while `comparisonIso` and `appIso` are the canonical functor/object interfaces for downstream use.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.Sections.UnderlyingComparison

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Module.Derived.Sections.UnderlyingComparison

end
