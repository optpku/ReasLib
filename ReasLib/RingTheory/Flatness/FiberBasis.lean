/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.TFAE
public import ReasLib.LinearAlgebra.UniversallyInjective.Quotient
public import ReasLib.RingTheory.Flat.Projective.GeometricallyIntegral
public import ReasLib.RingTheory.Module.Support.LinearMap

/-!
# Linear maps on residue fibers

This module re-exports criteria for universal injectivity based on reduction modulo ideals.
It also exposes the loci in the prime spectrum where a linear map becomes injective,
surjective, or bijective after localization or after base change to a residue field.
-/

@[expose] public section

open AlgebraicGeometry CommRingCat

universe u v

namespace Module

end Module
