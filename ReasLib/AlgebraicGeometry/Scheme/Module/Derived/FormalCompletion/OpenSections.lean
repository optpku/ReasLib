/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.Cohomology

/-!
# Perfect complexes and cohomology in formal completion

This module re-exports the perfect-complex and cohomology modules for formal-completion
systems. The imports concern derived global sections after tensoring a completion
system with a perfect complex, including pseudo-coherence and base change at the
individual stages of the system.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.DerivedCategory
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh

namespace AlgebraicGeometry.Scheme.ModuleDerived.FormalCompletion.System

end AlgebraicGeometry.Scheme.ModuleDerived.FormalCompletion.System
