/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Imports for the dimension theory of flat local maps

This module re-exports the theory of flat and essentially finite type ring homomorphisms,
along with basic results on residue fields of local rings and the maps they inherit from
local homomorphisms. It also re-exports the basics of Krull dimension and algebraic independence.
-/

@[expose] public section

universe u v

namespace RingHom.DimensionFormula

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable [IsDomain A] [IsDomain B]
variable [IsLocalRing A] [IsLocalRing B]

end RingHom.DimensionFormula
