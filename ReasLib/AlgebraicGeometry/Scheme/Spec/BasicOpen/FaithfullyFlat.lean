/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.AlgebraicGeometry.Scheme.Spec.BasicOpen.Closure

/-!
# Faithfully flat ring maps and closures of principal open unions

This module re-exports the theory of faithfully flat ring maps, including their
characterization as flat maps that are surjective on prime spectra. It also
re-exports the affine description of the scheme-theoretic closure of a finite
union of principal opens via the kernel of the map to a product of localizations.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Spec.BasicOpenUnion

variable {R : Type u} [CommRing R] {r : ℕ}

end AlgebraicGeometry.Spec.BasicOpenUnion
