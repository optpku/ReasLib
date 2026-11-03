/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Degree
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Multiplicity
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hilbert--Samuel Functions in Short Exact Sequences

@stack 00K6
@stack 00KC

The Artin--Rees decomposition and its polynomial-degree consequences are
packaged here independently of any chapter-local proof staging.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace Ideal.HilbertSamuel

namespace ShortExact

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {S : ShortComplex (ModuleCat.{v} R)}

section MiddleFinite

variable [Module.Finite R S.X₂]

end MiddleFinite

section Degree

variable [Module.Finite R S.X₂]

end Degree

/-! ### Canonical polynomial and degree consequences -/

section Canonical

variable [Module.Finite R S.X₂]

end Canonical

section Additivity

end Additivity

end ShortExact

end Ideal.HilbertSamuel
