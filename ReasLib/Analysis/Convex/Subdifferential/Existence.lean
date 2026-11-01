/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import ReasLib.Analysis.Convex.EffectiveDomainInterior
public import ReasLib.Analysis.Convex.Separation
public import ReasLib.Analysis.Convex.Subdifferential.Basic
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousDual
public import ReasLib.Analysis.Convex.SubdifferentialExistence

/-!
The canonical public module supplies the source subdifferential existence theorems,
including the algebraic and continuous-dual interfaces. Keeping these declarations
in one module also preserves their generated auxiliary theorem names.
-/
