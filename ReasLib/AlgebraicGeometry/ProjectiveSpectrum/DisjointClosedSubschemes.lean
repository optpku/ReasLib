/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Tactic.CrossRefAttribute

/-!
# Imports for closed subschemes of projective spectra

This module re-exports the basic theory of `Proj` of a graded ring,
including its standard affine open cover. It also re-exports the theory
of closed immersions of schemes, including the closed immersions defined
by ideal sheaves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Proj

end AlgebraicGeometry.Proj
