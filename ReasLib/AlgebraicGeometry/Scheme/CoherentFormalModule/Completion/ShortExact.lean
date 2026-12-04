/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Neighborhood

/-!
# Short exactness and sections near a closed subscheme

This module re-exports the short-exact-sequence interface for short complexes
alongside the nested-ideal setup for affine algebraization. It also exports the
sections diagram over open neighborhoods of the support of an ideal sheaf.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry Scheme
open Scheme.CoherentCompletion

noncomputable section

universe u

set_option allowUnsafeReducibility true in
-- Local declaration justification (localized automation): unfold `Scheme.Opens.toScheme` so typeclass search finds the canonical Noetherian open-restriction instance.
attribute [local reducible] Scheme.Opens.toScheme

namespace AlgebraicGeometry.AffineAlgebraizationSetup

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end AlgebraicGeometry.AffineAlgebraizationSetup
