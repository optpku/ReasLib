/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Basic
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude

/-!
# Cotangent complex of a local complete intersection

The full cotangent complex of a local complete intersection ring map is perfect
with Tor-amplitude in `[-1, 0]`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory.DerivedTensor

universe u

namespace RingHom.CotangentComplex

end RingHom.CotangentComplex

namespace Algebra.CotangentComplex

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

end Algebra.CotangentComplex
