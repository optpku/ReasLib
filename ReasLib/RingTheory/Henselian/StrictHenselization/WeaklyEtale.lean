/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.RingHom.WeaklyEtale

@[expose] public section

/-!
# Weakly Étale Maps and Strict Henselizations
-/

universe u v

namespace RingHom

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

/-- A local ring homomorphism induces isomorphisms on strict henselizations when every
local comparison commuting with the two structural maps is bijective. -/
def IsIsoOnStrictHenselizations (φ : R →+* S) [IsLocalHom φ] : Prop :=
  ∀ {Rsh : Type u} {Ssh : Type v}
    [CommRing Rsh] [Algebra R Rsh] [IsStrictHenselizationOf R Rsh]
    [CommRing Ssh] [Algebra S Ssh] [IsStrictHenselizationOf S Ssh]
    (comparison : Rsh →+* Ssh), IsLocalHom comparison →
      comparison.comp (algebraMap R Rsh) = (algebraMap S Ssh).comp φ →
        Function.Bijective comparison

namespace IsIsoOnStrictHenselizations

end IsIsoOnStrictHenselizations

namespace WeaklyEtale

end WeaklyEtale

end RingHom
