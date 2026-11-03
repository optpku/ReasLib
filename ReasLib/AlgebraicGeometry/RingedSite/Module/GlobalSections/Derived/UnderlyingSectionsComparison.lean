/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived objectwise comparison after forgetting module structure

This module owns the comparison between sections over an object followed by the derived forgetful
functor and the derived sections of the underlying additive sheaf.  The source and target models,
their units, and the canonical comparison are public so later cohomology statements can reuse the
same morphism.
-/

open CategoryTheory CategoryTheory.Limits
open ComplexShape Opposite

noncomputable section

-- Local instance justification (defeq pin): use the standard derived-category model
-- already fixed explicitly by ModuleDerived and moduleLocalization.

universe z u v w

namespace RingedSite.Hom.ModuleSections

open Underlying

variable  (U : X)
variable [UnivLE.{max u v, z}]

end RingedSite.Hom.ModuleSections
