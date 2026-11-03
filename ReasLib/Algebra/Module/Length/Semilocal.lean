/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.CompositionSeries.Localization
public import ReasLib.Algebra.Module.CompositionSeries.ResidueField
public import ReasLib.Algebra.Module.CompositionSeries.RestrictScalars

/-!
# Length under a local base ring

This file owns the residue-degree formula for restricting a finite-length module
along an algebra over a local ring. The primary statement uses `finsum`, so its
interface does not depend on an arbitrary enumeration of maximal ideals.

@stack 02M0
-/

@[expose] public section

open scoped BigOperators
open IsLocalRing

universe u v w

namespace Module

variable {A : Type u} {B : Type v} {M : Type w}
variable [CommRing A] [CommRing B] [IsLocalRing A] [Algebra A B]
variable [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

end Module
