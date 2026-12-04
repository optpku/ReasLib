/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Localization
public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation

/-!
# Flatness and basic open sets

This module re-exports flatness of ring localizations and criteria for checking module
flatness after localization at maximal ideals or on a cover by basic open sets. It also
re-exports the prime spectrum notation `D(f)` for the basic open where `f` is invertible
and `V(T)` for the common zero locus of a set `T`.
-/

@[expose] public section

universe u v w

open PrimeSpectrum
open scoped PrimeSpectrum

