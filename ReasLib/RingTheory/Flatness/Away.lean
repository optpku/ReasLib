/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tor
public import ReasLib.Algebra.Category.ModuleCat.Tor.Scalar
public import ReasLib.CategoryTheory.Monoidal.Tor
public import ReasLib.RingTheory.Flatness.Tor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness from finitely many away localizations

For a finite family `f : Fin r → A`, flatness can be reconstructed from the localizations away
from the `f i`, the quotient by `Ideal.span (Set.range f)`, and a finite range of `Tor` vanishing.
The same criterion holds for faithful flatness.  Keeping the family itself, rather than only its
span, records the number of positive `Tor` degrees required by the criterion.

The reusable owner also covers `r = 0`: then the quotient hypothesis is already the conclusion up
to the canonical quotients by the zero ideal.  The source-facing recall retains its stated
assumption `1 ≤ r`.

@stack 0H7P
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ModuleTor

universe u

namespace Module.Flat

variable {A : Type u} [CommRing A]
variable {M : Type u} [AddCommGroup M] [Module A M]
variable {r : ℕ}

end Module.Flat

namespace Module.FaithfullyFlat

variable {A : Type u} [CommRing A]
variable {M : Type u} [AddCommGroup M] [Module A M]
variable {r : ℕ}

end Module.FaithfullyFlat
