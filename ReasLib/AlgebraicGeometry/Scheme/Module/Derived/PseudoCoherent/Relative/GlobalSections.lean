/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.GlobalSections
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.BoundednessDetection
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.PseudoCoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Chow.Derived.Restriction

/-!
# Derived global sections and relative pseudo-coherence

This module reexports the projective-space framework for detecting pseudo-coherence
by derived global sections of twists and by derived Hom from perfect complexes. It
also brings together relative pseudo-coherence over flat locally finitely presented
morphisms and restriction of derived Chow presentations to opens.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped CartesianClosed CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
