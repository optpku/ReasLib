/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.AlgebraicGeometry.FiniteNormalAlgebra
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.FiniteEtale

/-!
# Finite etale covers of a normal punctured spectrum

This file packages the global-sections functor and its extension criterion for
Noetherian normal local rings of dimension at least two.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry ENat

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

variable {A : Type u} [CommRing A] [IsLocalRing A]

variable [IsNoetherianRing A] [IsNormalRing A]

end AlgebraicGeometry.PuncturedSpectrum

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
