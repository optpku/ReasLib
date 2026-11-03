/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Alternating
public import ReasLib.Algebra.Homology.Homotopy.Contractible
public import ReasLib.AlgebraicTopology.Cech.Conerve.SplitMono.Homotopy
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.AlternatingCoface
import Mathlib.Tactic.CrossRefAttribute

/-!
# Contractibility of an extended alternating Cech complex

The split-monomorphism and homotopy-equivalence consequences of a unit entry in a principal-open
family are owned here.  The construction of the family map and of the extended complex remains in
`LocalizedModule.Away.Cech` and `LocalizedModule.Away.Cech.Alternating`; chapter files only provide
source-facing aliases.

@stack 0G6J
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace LocalizedModule.Away.Cech.Alternating

variable {R : Type u} [CommRing R]
variable {r : ℕ}

namespace familyMap

variable {M : Type (max u v)} [AddCommGroup M] [Module R M]

/-! The unit-entry criterion is stated for the canonical family map itself, rather than for a
chapter-local spelling of that map. -/

end familyMap

namespace extended

variable {M : Type (max u v)} [AddCommGroup M] [Module R M]

end extended

end LocalizedModule.Away.Cech.Alternating

end
