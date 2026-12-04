/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Henselization
public import ReasLib.AlgebraicGeometry.Scheme.Henselization.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField

/-!
# Henselizations and pointed étale neighborhoods

This module re-exports the spectra of henselizations and strict henselizations
of scheme local rings, the lifting interface for pointed étale neighborhoods,
and the residue field maps induced by scheme morphisms.
-/

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme

end
