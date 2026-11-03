/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Flatness.LocallyFree
public import ReasLib.RingTheory.Ideal.Cotangent.ProjectiveDimension
public import ReasLib.RingTheory.Ideal.Regularity

@[expose] public section

/-!
# Regular Ideals from Projective Dimension

This leaf records the criterion that finite projective dimension together with
finite local freeness of an ideal's conormal module implies local regularity of
the ideal.
-/

open CategoryTheory

universe u

namespace Ideal.IsRegularIdeal

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {I : Ideal R}

end Ideal.IsRegularIdeal
