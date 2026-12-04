/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FourierMukai.ConstantFamily
public import ReasLib.AlgebraicGeometry.Scheme.FourierMukai.RelativeEquivalence

/-!
# Fourier–Mukai objects and fibers over rational points

This module re-exports the construction of the fiber of a smooth proper
scheme at a rational section, obtained by pullback along that section.
It brings that construction together with the relative Fourier–Mukai
imports, finite-type morphisms, and algebraically closed fields.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

