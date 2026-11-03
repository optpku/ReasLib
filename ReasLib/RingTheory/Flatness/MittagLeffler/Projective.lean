/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Module.CountablyGenerated.Operations
public import ReasLib.LinearAlgebra.UniversallyInjective
public import ReasLib.RingTheory.Finiteness.Projective.CountablyGenerated
public import ReasLib.RingTheory.Flatness.MittagLeffler.DirectSum

/-!
# Projectivity criteria for Mittag-Leffler modules

This file owns the projectivity characterization of flat Mittag-Leffler modules. The primary API
lives in `Module.Projective`, with closure facts in `Module.MittagLeffler`.
-/

@[expose] public section

universe u v w x

namespace Module.MittagLeffler

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.MittagLeffler

namespace Module.Projective

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.Projective

namespace LinearMap.UniversallyInjective

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

end LinearMap.UniversallyInjective
