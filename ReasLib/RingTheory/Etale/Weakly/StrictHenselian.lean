/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.IsEpi
public import ReasLib.RingTheory.Etale.Weakly
public import ReasLib.RingTheory.Henselian.StrictHenselian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Weakly etale algebras over strictly henselian local rings

A local weakly etale algebra over a strictly henselian local ring is already isomorphic to its
base ring.

@stack 092Z
-/

@[expose] public section

universe u v

namespace Algebra.WeaklyEtale

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable [StrictHenselianLocalRing A] [IsLocalRing B]

end Algebra.WeaklyEtale
