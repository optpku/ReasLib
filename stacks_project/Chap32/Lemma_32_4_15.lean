/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Limit.Ample
import StacksCheckRecall

open CategoryTheory Limits AlgebraicGeometry

universe u

/- Lemma 32.4.15: in Situation 32.4.5, let `ℒ₀` be an invertible sheaf of modules on the
distinguished stage `S₀`. If its pullback to the limit scheme `S` is ample, then after passing to
some stage `Sᵢ` over `S₀`, the pullback `ℒᵢ` is ample. -/

