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
public import ReasLib.RingTheory.Smooth.Factorization.RightSingularControl
public import ReasLib.RingTheory.Smooth.Standard.Element.Selected

/-!
# Principal-annihilator right singular control

This leaf specializes finite common factorizations to compatible maps modulo
the fourth power of a principal parameter.
-/

@[expose] public section

universe u v w x

namespace AlgHom.CommonFactorisation.Finite.RightSingularControl

variable {R : Type u} {A : Type v} {D : Type w} {Λ : Type x}
variable [CommRing R] [CommRing A] [CommRing D] [CommRing Λ]
variable [Algebra R A] [Algebra R D] [Algebra R Λ]

end AlgHom.CommonFactorisation.Finite.RightSingularControl
