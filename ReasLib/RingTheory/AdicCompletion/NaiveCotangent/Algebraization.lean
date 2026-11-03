/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.Jacobian
public import ReasLib.RingTheory.AdicCompletion.TopologicallyFiniteType
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Algebraization of elementary completed Jacobian presentations

A topologically finite type algebra over a Noetherian pair admits a finite type
algebraization when a finite completed-polynomial presentation satisfies an
elementary Jacobian criterion.
-/

@[expose] public section

universe u

open PrimeSpectrum
open scoped PrimeSpectrum

namespace Algebra.NaiveCotangent.Adic
open Presentation

end Algebra.NaiveCotangent.Adic
