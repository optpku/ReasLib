/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.RingTheory.Algebraic.LinearIndependent
public import Mathlib.Basic.Complex.Basic

/-!
# Spectra of linear endomorphisms

This module brings together Mathlib's algebraic spectrum and the algebra of
linear endomorphisms. Its imports also provide a dimension theory for vector
spaces, linear independence criteria involving algebraicity, and the complex
numbers. In an algebra, the spectrum of an element consists of the scalars
whose difference from that element is not a unit.
-/

@[expose] public section

open scoped Cardinal

universe u

namespace Module.End

end Module.End
