/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.Separable.Generated.Properties
public import ReasLib.RingTheory.KrullDimension.FiniteType.Local
public import ReasLib.RingTheory.Smooth.AtPrime
public import ReasLib.RingTheory.Smooth.Local.Regularity

/-!
# Regularity criteria for smooth algebras over fields

This leaf separates the reusable local regularity facts from the textbook
presentation by a `List.TFAE`.  The numerical criteria use the intrinsic
point dimension `topologicalKrullDimAt` rather than a chosen decomposition
into local Krull dimension and residue transcendence degree.
@stack 00TT
@stack 00TS
@stack 00TV
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace Algebra.IsSmoothAt

end Algebra.IsSmoothAt

namespace Algebra.IsSmoothAt

end Algebra.IsSmoothAt

namespace Algebra.SmoothAtPrime

variable {k : Type u} {S : Type v}
variable [Field k] [CommRing S] [Algebra k S]
variable [Algebra.FiniteType k S] [IsAlgClosed k]

end Algebra.SmoothAtPrime
