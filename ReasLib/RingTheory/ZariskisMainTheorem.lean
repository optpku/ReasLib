/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# Algebraic Zariski's Main Theorem

This module re-exports Mathlib's algebraic form of Zariski's Main Theorem.
For a finite-type algebra that is quasi-finite at a prime, it identifies a
principal neighborhood of the prime with the corresponding localization of the
integral closure of the base ring in the algebra. The exported results also
allow the integral closure to be replaced by a subalgebra finite over the base.
-/

@[expose] public section

universe u v

namespace Algebra.QuasiFiniteAt

end Algebra.QuasiFiniteAt
