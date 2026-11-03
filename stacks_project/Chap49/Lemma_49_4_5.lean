/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.TraceElement
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open Algebra.RelativeDualizingModule
open Algebra.RelativeDualizingModule.TraceElement

universe u

/- Lemma 49.4.5: a section of the relative dualizing module is a trace element if
it is a trace element after localization at each member of a finite family generating
the unit ideal. -/

