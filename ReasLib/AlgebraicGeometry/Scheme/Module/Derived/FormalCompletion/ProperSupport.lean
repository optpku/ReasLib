/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.Concentration
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Proper.Henselian
import ReasLib.RingTheory.Henselian.InverseLimit

/-!
# Formal completion and proper support

This module re-exports the concentration module for formal completion, whose imports
concern pseudo-coherent complexes and sections on opens of completion systems. It uses
additional imports on proper morphisms over henselian bases and on inverse limits of
henselian pairs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.DerivedCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
