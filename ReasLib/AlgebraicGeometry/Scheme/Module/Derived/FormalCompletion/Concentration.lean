/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.PseudoCoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.OpenSections

/-!
# Cohomological concentration on formal completions

This module collects pseudo-coherence and derived sections on opens of a
formal completion. These interfaces provide the setting for studying which
degrees of cohomology can occur in complexes on the completion and in their
derived sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.DerivedCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
