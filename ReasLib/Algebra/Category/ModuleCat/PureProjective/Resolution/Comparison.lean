/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import ReasLib.Algebra.Category.ModuleCat.PureProjective.Resolution

/-!
# Imports for comparison of pure projective resolutions

This module re-exports pure projective resolutions of modules over a commutative ring
and the homotopy category of complexes. Together these imports provide universally
exact augmented chain complexes with pure projective terms and a category in which
homotopic chain maps agree.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ModuleCat.PureProjectiveResolution

variable {A : Type u} [CommRing A]
variable {M N : ModuleCat.{v} A}

end ModuleCat.PureProjectiveResolution
