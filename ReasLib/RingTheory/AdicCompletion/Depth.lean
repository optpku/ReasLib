/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.Ideal.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing

/-!
# Adic completion and depth

This module brings together the algebra structure on adic completions,
localization at prime ideals, and Krull dimension. It re-exports depth
defined via regular sequences, extension of ideals to prime localizations,
and dualizing complexes over Noetherian rings.
-/

@[expose] public section

open CategoryTheory
open scoped ENat

universe u v

namespace AdicCompletion

end AdicCompletion
