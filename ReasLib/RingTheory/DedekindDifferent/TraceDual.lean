/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DedekindDomain.Different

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
