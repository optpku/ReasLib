/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.Maps
public import ReasLib.RingTheory.KrullDimension.QuasiFinite

@[expose] public section

/-!
# Local Krull dimension for etale maps

@stack 07QP

This leaf specializes the faithfully-flat and quasi-finite comparison API to
an etale algebra map.
-/

universe u v

namespace Algebra.Etale

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
  [Algebra.Etale A B]

end Algebra.Etale

namespace RingHom.Etale

end RingHom.Etale
