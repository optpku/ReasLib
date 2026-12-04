/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.LocalCohomology
public import ReasLib.Algebra.Module.DifferentialOperator.Derivation

/-!
# Imports for local cohomology and module derivations

This module re-exports mathlib's construction of local cohomology as the direct
limit of `Ext` from quotients by powers of an ideal. It also re-exports the
Leibniz rule for a module endomorphism along a derivation of the base ring.
-/

@[expose] public section

universe u

namespace Ideal.LocalCohomology

variable {A : Type u} [CommRing A]

end Ideal.LocalCohomology
