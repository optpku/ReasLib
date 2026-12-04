/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.NormalCone
public import ReasLib.Analysis.Convex.Subdifferential
public import ReasLib.Analysis.Convex.Subdifferential.Predicate

/-!
Compatibility module for the canonical algebraic subdifferential API.

`ReasLib.Analysis.Convex.Subdifferential` provides the definitions, the
`SubgradientSelection` structure, and all lemmas from the source API. Reusing
those declarations preserves the target's public names and keeps the two import
paths on the same definitions.
-/
