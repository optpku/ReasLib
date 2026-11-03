/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution.Bounded
public import ReasLib.RingTheory.Depth

/-!
# Projective dimension over regular local rings

This leaf owns the module-wise homological consequences of regular localness expressed through
module depth, bounded finite free resolutions, and projective dimension. These statements are
useful independently of the Chapter 10 proof route and retain no universe-lift or
restriction-of-scalars implementation details.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end IsRegularLocalRing
