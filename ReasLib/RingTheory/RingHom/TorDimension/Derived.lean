/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.TorDimension
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude

/-!
# Derived characterization of ring-map Tor dimension

This leaf compares the intrinsic uniform `Tor`-vanishing predicates with the
degree-zero derived-tensor formulation.  Algebraic consumers can import the
lighter intrinsic owner without choosing a derived-tensor model.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom
