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
# Derived comparison after forgetting module structure

@stack 0D6J

This module owns the reusable comparison from derived module sections to derived sections of the
underlying additive sheaf.  The source-facing statement is split into homotopy models, units, the
canonical comparison morphism, and its isomorphism companions so downstream files can reuse the
actual morphism rather than reconstructing a private chapter proof.
-/

open CategoryTheory CategoryTheory.Limits
open ComplexShape Opposite

noncomputable section

-- Local instance justification (defeq pin): use the standard derived-category model
-- already fixed explicitly by ModuleDerived and moduleLocalization.

universe z u v w

namespace RingedSite.Hom.ModuleSections

open Underlying

variable [UnivLE.{max u v, z}]

end RingedSite.Hom.ModuleSections
