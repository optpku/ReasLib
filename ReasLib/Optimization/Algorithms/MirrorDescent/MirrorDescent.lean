/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousDual
public import ReasLib.Analysis.Optimization.MirrorDescent

/-!
The canonical public module supplies the Mirror-C functional, update objective,
trajectory predicate, and one-step optimality lemmas. This compatibility path
reexports the same definitions and trajectory predicate.
-/
