/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Henselian.Finite
public import ReasLib.RingTheory.QuasiFinite.FiniteType
public import ReasLib.RingTheory.QuasiFinite.Localization

@[expose] public section

/-!
# Quasi-finite local algebras over henselian bases

This leaf records the primewise finite and henselian consequences of a
finite-type quasi-finite algebra over a henselian local ring.  The statements
are independent of the construction of a henselization and therefore belong
to the reusable local-algebra layer.
-/

universe u v

open IsLocalRing

namespace HenselianLocalRing

namespace QuasiFiniteAt

variable {R : Type u} {S : Type v}
variable [hCommR : CommRing R] [hCommS : CommRing S] [hRS : Algebra R S]
variable [hR : HenselianLocalRing R]

include hCommR hCommS hRS hR

end QuasiFiniteAt

namespace QuasiFinite

variable {R : Type u} {S : Type v}
variable [hCommR : CommRing R] [hCommS : CommRing S] [hRS : Algebra R S]
variable [hR : HenselianLocalRing R]

include hCommR hCommS hRS hR

end QuasiFinite

end HenselianLocalRing
