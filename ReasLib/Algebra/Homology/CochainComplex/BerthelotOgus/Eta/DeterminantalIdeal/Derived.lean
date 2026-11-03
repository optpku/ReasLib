/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.DerivedInvariance
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.DeterminantalIdeal
public import ReasLib.Algebra.Homology.CochainComplex.Nat.Bounded
public import ReasLib.Algebra.Homology.CochainComplex.Nat.Derived
public import ReasLib.Algebra.Homology.CochainComplex.Nat.Termwise
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.RingTheory.Ideal.Principal.Regular

/-!
# Derived invariance of principality for nonnegative eta determinantal ideals

A bounded-above termwise finite-free nonnegative complex is compared through its canonical
extension by zero.  Derived invariance of the integer determinantal ideal, followed by
cancellation of the visible regular power, transports principality in a fixed degree.
@stack 0GSW
-/

@[expose] public section

open CategoryTheory
open scoped nonZeroDivisors

universe u

namespace CochainComplex.BerthelotOgus.Nat.DeterminantalIdeal

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Nat.DeterminantalIdeal
