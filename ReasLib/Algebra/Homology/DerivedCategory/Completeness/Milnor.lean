/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Completion
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Tor
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Cohomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Milnor sequences for derived completion

Over a Noetherian ring, derived completion is represented by the positive
ideal-power quotient tensor tower.  Its cohomology therefore fits into the
Milnor short exact sequence; for a module, the two outer towers are the
canonical positive ideal-power Tor systems.

@stack 0EET
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

-- Local instance justification (search instability): expose the standard
-- derived localization only while stating the completion Milnor sequences.
attribute [local instance] HasDerivedCategory.standard

namespace DerivedCategory.DerivedCompletion.Milnor

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

-- Local declaration justification (source-local notation): abbreviate the selected homology
-- functor in the two source-facing Milnor sequence statements.
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat A)

-- Proof strategy: ext stages and transition maps, then rewrite homology of the derived tensor
-- with a degree-zero module by the canonical Tor identification.

-- Proof strategy: apply `IsDerivedLimit.cohomologyShortExact` to the ideal-power tensor
-- tower and rewrite its two homology systems with `moduleTensorHomologySystem_eq_torSystem`.

-- Proof strategy: apply the general Milnor cohomology short exact sequence to the selected
-- derived limit of `tensorSystem I K.obj` and normalize the two adjacent cohomological degrees.

end DerivedCategory.DerivedCompletion.Milnor
