/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.RigSmooth
public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType.BaseChange
public import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Imports for base change of rig-smooth maps

This module re-exports rig-smooth algebras and continuous maps. For an adic
pair, rig-smoothness requires topological finite type and a power of the
ideal of definition that annihilates the first `Ext` group out of the
completed naive cotangent complex with coefficients in every module. The
other imports cover base change for topologically finite type algebras and
the basic theory of prime spectra.
-/

@[expose] public section

universe u

open Algebra.TopologicallyFiniteType
open PrimeSpectrum

namespace Algebra.RigSmooth

end Algebra.RigSmooth
