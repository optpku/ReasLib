/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.QuasiFinite.FiniteType
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Quasi-finiteness under base change

This leaf records the pointwise and global base-change criteria behind the
standard stability theorem for quasi-finite ring maps.

@stack 00PP
@stack 00PN
-/

universe u v w x

open TensorProduct
open Algebra.TensorProduct

namespace Algebra.QuasiFiniteAt

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {A : Type w} [CommRing A] [Algebra R A]

end Algebra.QuasiFiniteAt

namespace Algebra.QuasiFinite

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {A : Type w} [CommRing A] [Algebra R A]

end Algebra.QuasiFinite

namespace Algebra.FiniteType.QuasiFinite

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {A : Type w} [CommRing A] [Algebra R A]

end Algebra.FiniteType.QuasiFinite

namespace Algebra.FiniteType

variable {R : Type u} {S : Type v} {R' : Type w} {S' : Type x}
variable [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
variable [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S'] [Algebra R' S']
variable [IsScalarTower R S S'] [IsScalarTower R R' S']

end Algebra.FiniteType
