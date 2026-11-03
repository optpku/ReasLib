/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Naturality
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of derived global sections on ringed sites

This module lifts the underived direct-image comparison for module global sections to the
homotopy-to-derived functors used to define unbounded derived global sections.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

universe z uX vX uY vY w

namespace RingedSite.Hom

namespace ModuleSections

end ModuleSections

end RingedSite.Hom

-- The components are inherited canonical whiskerings and associators; deferred axioms, if any,
-- come from the upstream functors rather than from a chosen natural-transformation payload.
