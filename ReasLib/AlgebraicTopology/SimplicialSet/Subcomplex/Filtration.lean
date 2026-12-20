/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.Subcomplex.AdjoinSimplex
public import Mathlib.Order.RelSeries

/-!
# Filtrations by adjoining nondegenerate simplices

The structure `singleSimplex.Attachment U W` records the simplex and equations witnessing one
attachment step from `U` to `W`. A `singleSimplex.Filtration V` retains this data at every finite
stage, while `singleSimplex.extensionRel` and `RelSeries` provide a proposition-valued forgetful
view. Finite simplicial sets admit finite filtrations by these steps.
-/

@[expose] public section

open CategoryTheory

universe u

namespace SSet.Subcomplex

variable {V : SSet.{u}}

namespace singleSimplex

/-- The relation on subcomplexes in which the second is obtained from the first by a
single-simplex attachment. -/
@[stacks 018S "single-simplex extension relation"]
def extensionRel (V : SSet.{u}) : SetRel V.Subcomplex V.Subcomplex :=
  { p | Nonempty (Attachment p.1 p.2) }

/-- A finite filtration of subcomplexes in which every adjacent pair carries explicit
single-simplex attachment data. -/
@[stacks 018S "attachment-valued single-simplex filtration"]
structure Filtration (V : SSet.{u}) where
  /-- The number of attachment steps. -/
  length : ℕ
  /-- The subcomplex at each stage of the filtration. -/
  stage : Fin (length + 1) → V.Subcomplex
  /-- The explicit single-simplex attachment between each pair of adjacent stages. -/
  attachment : ∀ i : Fin length,
    Attachment (stage (Fin.castSucc i)) (stage i.succ)

namespace Filtration

/-- The filtration with one stage and no attachments. -/
@[stacks 018S "one-stage single-simplex filtration"]
def singleton (U : V.Subcomplex) : Filtration V where
  length := 0
  stage := fun _ => U
  attachment := Fin.elim0

/-- The initial subcomplex of an attachment-valued filtration. -/
@[stacks 018S "initial stage of an attachment-valued filtration"]
def head (F : Filtration V) : V.Subcomplex :=
  F.stage 0

/-- The final subcomplex of an attachment-valued filtration. -/
@[stacks 018S "final stage of an attachment-valued filtration"]
def last (F : Filtration V) : V.Subcomplex :=
  F.stage ⟨F.length, Nat.lt_succ_self F.length⟩

/-- Prepend one attachment to an attachment-valued filtration. -/
@[stacks 018S "prepend an attachment to a filtration"]
def cons (F : Filtration V) {U : V.Subcomplex} (A : Attachment U F.head) :
    Filtration V where
  length := F.length + 1
  stage := Fin.cases U F.stage
  attachment := Fin.cases A F.attachment

end Filtration

end singleSimplex

end SSet.Subcomplex
