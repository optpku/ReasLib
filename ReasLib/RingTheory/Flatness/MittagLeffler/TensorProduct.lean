/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Flatness.MittagLeffler.Properties

@[expose] public section

/-!
# Tensor-Product Characterization of Mittag-Leffler Modules

This leaf owns the characterization of Mittag-Leffler modules by injectivity
of tensor products against arbitrary products of modules.

@stack 059M
@stack 05CN
@stack 05CT
-/

open scoped TensorProduct

universe u v w x

namespace Module.MittagLeffler

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.MittagLeffler

namespace Module.MittagLeffler.RestrictScalars

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module S M] [Module R M]
variable [IsScalarTower R S M]

end Module.MittagLeffler.RestrictScalars
