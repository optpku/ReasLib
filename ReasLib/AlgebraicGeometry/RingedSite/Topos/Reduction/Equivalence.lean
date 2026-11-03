/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Reduction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Common-site reductions of ringed-topos equivalences

A ringed-topos equivalence admits a reduction in which both presentations use one site and one
structure sheaf.  Keeping this specialization separate lets ordinary site-reduction consumers
avoid depending on its additional common-presentation API.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v w uI uG

namespace RingedSite.ToposHom

open Functor.IsDenseSubsite

variable [UnivLE.{max u v, w}]

-- The common-site carrier, structure sheaf, and comparisons are explicit fields or definitions;
-- any `sorryAx` is inherited from Prop-valued compatibility/equivalence obligations.

end RingedSite.ToposHom
