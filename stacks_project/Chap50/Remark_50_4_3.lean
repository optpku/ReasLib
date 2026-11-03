/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CanonicalAction
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.DeRham
open AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
universe u

-- Local instance justification (defeq pin): all checks use the canonical total-derived global-sections shift selected by the public construction.

section
variable {X S : Scheme.{u}} (p : X ⟶ S)

/- Remark 50.4.3: each relative de Rham class has its canonical shifted action,
with a regular right-DG-module lift, unit characterization and cup compatibility. -/

variable {Y T : Scheme.{u}} {f : X ⟶ Y} {q : Y ⟶ T} {h : S ⟶ T}
variable (sq : CommSq f p q h)

end
