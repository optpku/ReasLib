/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.RingHom.Finite
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
public import ReasLib.RingTheory.LocalRing.ResidueField.Under
public import ReasLib.RingTheory.Spectrum.Maximal.Over

@[expose] public section

/-!
# Finite algebras over local rings

This leaf contains local-ring criteria for finite algebras expressed by the
fiber of prime ideals over the closed point of the base, together with the
basic locality theorem for finite maps between local rings.
-/

universe u v

open scoped TensorProduct
open IsLocalRing

namespace IsLocalRing

end IsLocalRing

namespace RingHom

end RingHom

namespace Algebra

end Algebra

namespace MaximalSpectrum

end MaximalSpectrum

namespace Ideal.ResidueField

end Ideal.ResidueField
