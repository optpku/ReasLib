/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Residue-field projective dimension

This leaf records the two complementary bounds used for a Noetherian local ring: the cotangent
space gives a lower bound for the residue-field projective dimension, while finite projective
dimension gives an upper bound by Krull dimension.  Koszul complexes, minimal resolutions, and
Buchsbaum--Eisenbud rank calculations remain proof infrastructure rather than public data.
-/

@[expose] public section

universe u

open CategoryTheory

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end IsLocalRing
