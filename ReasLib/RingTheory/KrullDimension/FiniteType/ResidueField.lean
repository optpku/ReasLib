/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.KrullDimension.FiniteType
public import ReasLib.RingTheory.KrullDimension.Prime
public import ReasLib.RingTheory.LocalRing.ResidueField.Transcendence
public import Mathlib.RingTheory.Ideal.Height

@[expose] public section

/-!
# Residue fields of finite-type algebras

This leaf packages the dimension formulas for a prime quotient and its residue
field in a finite-type algebra over a field.  The APIs use prime ideals because
the quotient and residue-field constructions are both canonically owned by
`Ideal`; the coheight occurrence is the corresponding `PrimeSpectrum` point.
-/

namespace Algebra.FiniteType

universe u v

end Algebra.FiniteType
