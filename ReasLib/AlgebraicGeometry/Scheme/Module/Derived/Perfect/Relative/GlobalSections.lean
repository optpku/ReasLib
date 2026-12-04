/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Relative.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative.GlobalSections

/-!
# Relative perfectness and derived global sections

This module gathers perfect complexes in the derived category of a ring,
relative perfectness along scheme fibers, and the relative pseudo-coherent
global-sections interface. The latter brings in pseudo-coherence for
projective space and for flat morphisms, together with derived restriction
for Chow morphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped CartesianClosed CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
