/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.Torsion.Stability
public import ReasLib.RingTheory.Algebra.Quotient.PrincipalPower
public import ReasLib.RingTheory.Smooth.Factorization.PrincipalPowerLift
public import ReasLib.RingTheory.Smooth.Standard.Element.Selected

/-!
# Principal-annihilator power lifts

This leaf specializes principal-power lifts to a factorization modulo the
eighth power of a principal parameter.
-/

@[expose] public section

universe u v w x

namespace AlgHom.Factorisation.Finite.PrincipalPowerLift

variable {R : Type u} {A : Type v} {Cbar : Type w} {Λ : Type x}
variable [CommRing R] [CommRing A] [CommRing Cbar] [CommRing Λ]
variable [Algebra R A] [Algebra R Λ]

end AlgHom.Factorisation.Finite.PrincipalPowerLift
