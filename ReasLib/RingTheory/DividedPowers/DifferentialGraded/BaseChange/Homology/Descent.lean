/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.RestrictScalars.Homology
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange.Homology
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange.Map.RestrictScalars
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.Homology.Descent

/-!
# Divided powers on homology from coefficient-change covers

Let `X` and `Y` be explicit base-change models of the same divided-power chain DGA, with
coefficient algebras `P` and `S`.  If `R → P` is flat, the original DGA has no positive
homology, and `P → S` is surjective, then coefficient change over `R` is a positive-acyclic
surjective presentation of the restricted target.  Intrinsic homology descent therefore gives
concrete divided powers on its canonical homology algebra.
-/

@[expose] public section

noncomputable section

universe u

namespace DividedPowerChainAlgebra.BaseChange.Descent

variable {R P S : Type u} [CommRing R] [CommRing P] [CommRing S]
variable [Algebra R P] [Algebra R S]

section Independence

variable {Q : Type u} [CommRing Q] [Algebra R Q]

end Independence

end DividedPowerChainAlgebra.BaseChange.Descent
