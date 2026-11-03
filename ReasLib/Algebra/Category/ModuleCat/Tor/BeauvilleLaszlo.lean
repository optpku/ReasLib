/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo
public import ReasLib.RingTheory.Ideal.Principal

import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor vanishing for Beauville-Laszlo glueing pairs

For a Beauville-Laszlo glueing pair, first Tor vanishes on principal-power ideals, on the quotient
by power torsion, and on the cokernel of `M → M_f`.

@stack 0BNZ
@stack 0BP0
@stack 0BP1
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped ModuleTor

namespace CategoryTheory.ModuleCat.Tor

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']

end CategoryTheory.ModuleCat.Tor
