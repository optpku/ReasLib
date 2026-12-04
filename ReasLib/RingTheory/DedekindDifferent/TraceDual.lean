/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DedekindDomain.Different

/-!
# Trace duals and the Dedekind different

This module re-exports Mathlib's trace duals of submodules and fractional ideals
and its different ideal for extensions of integral domains. The trace dual
consists of elements whose products with every element of the given submodule
have trace in the image of the base ring. The exported results include the
relation between divisibility of the different and ramification.
-/

@[expose] public section

universe u v w x

section Complementary

variable (A : Type u) (K : Type w) (B : Type v) (L : Type x)
variable [CommRing A] [CommRing K] [CommRing B] [CommRing L]
variable [algAK : Algebra A K] [algAB : Algebra A B]
variable [algBL : Algebra B L] [algKL : Algebra K L] [algAL : Algebra A L]
variable [towerAKL : IsScalarTower A K L] [towerABL : IsScalarTower A B L]

include algAB algAL towerAKL towerABL

end Complementary

section TraceDual

variable (A : Type u) (K : Type w) (B : Type v) (L : Type x)
variable [CommRing A] [Field K] [CommRing B] [Field L]
variable [Algebra A K] [Algebra A B] [Algebra B L] [Algebra K L] [Algebra A L]
variable [IsScalarTower A K L] [IsScalarTower A B L]

end TraceDual
