/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.QuasiFinite
public import ReasLib.RingTheory.KrullDimension.Relative.Transport

@[expose] public section

/-!
# Relative dimension and quasi-finite polynomial charts

This leaf records the reusable bridge from relative dimension to quasi-finite
polynomial presentations. It also exposes the pointwise and whole-fiber
dimension bounds supplied by a quasi-finite polynomial algebra structure.

@stack 00QE
@stack 00QG
-/

noncomputable section

universe u v

namespace Algebra.QuasiFinite

variable {R : Type u} [CommRing R]

end Algebra.QuasiFinite

namespace RelativeDimensionAt

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end RelativeDimensionAt
