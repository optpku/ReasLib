/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LocalRepresentation
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Local homotopy and lifting for strictly perfect complexes

The cover-wise predicates in this file are the reusable ringed-site layer.  They are independent
of the presentation of a ringed space as an opens site; the corresponding open-cover views live
in the ringed-space facade.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open RingedSite.Hom

noncomputable section

universe u v w

namespace RingedSite.CochainComplex

variable [UnivLE.{max u v, w}]

/- The cover-wise lifting predicate is kept separate from the null-homotopy predicate so that
   later mapping-cone and descent arguments can use it without unfolding either presentation. -/

namespace IsStrictlyPerfect





/- The bounds and vanishing hypotheses below are intentionally stated at the homology-map level.
   This keeps the API usable for any later source of acyclic or truncated complexes. -/
namespace NullHomotopy

end NullHomotopy

namespace Lift

end Lift

end IsStrictlyPerfect

end RingedSite.CochainComplex
