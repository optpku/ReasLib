/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import ReasLib.Topology.Catenary
public import ReasLib.Topology.Sober.Finite
public import ReasLib.Topology.Specialization.Dimension
import Mathlib.Tactic.DeriveFintype

/-!
# Twisted two-flag Alexandrov space

The finite poset with generic points `eta`, `xi`, an intermediate point `a`, and closed
points `p`, `q`, equipped with the Alexandrov upper-set topology. Immediate specializations are
the reversed Hasse covers `eta ⤳ p`, `eta ⤳ a`, `a ⤳ q`, `xi ⤳ p`, and `xi ⤳ q`.
This space is finite, sober, and catenary, but admits no integer dimension function: any
such function would require both `δ p = δ q + 1` along `eta` and `δ p = δ q` along `xi`.
-/

@[expose] public section

open TopologicalSpace

namespace TwistedFlags

/-- Points of the twisted two-flag poset. -/
inductive Point where
  /-- The first generic point, covering `p` and `a`. -/
  | eta
  /-- The second generic point, covering `p` and `q`. -/
  | xi
  /-- The intermediate point on the longer flag through `eta`. -/
  | a
  /-- A closed point covered by both generic points. -/
  | p
  /-- The closed point covered by `a` and by `xi`. -/
  | q
deriving DecidableEq

/-- The finite enumeration of the points of the twisted two-flag poset. -/
instance instFintypePoint : Fintype Point := derive_fintype% Point

/-- The covering relation of the twisted two-flag poset. -/
inductive Cov : Point → Point → Prop where
  /-- `p` is covered by `eta`. -/
  | p_eta : Cov .p .eta
  /-- `a` is covered by `eta`. -/
  | a_eta : Cov .a .eta
  /-- `q` is covered by `a`. -/
  | q_a : Cov .q .a
  /-- `p` is covered by `xi`. -/
  | p_xi : Cov .p .xi
  /-- `q` is covered by `xi`. -/
  | q_xi : Cov .q .xi

end TwistedFlags
