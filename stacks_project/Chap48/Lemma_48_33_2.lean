/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.CanonicalSource
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open RingedSpace.ModuleDerived.KFlat
open Scheme.ModuleDerived.CompactSupport
open scoped DerivedCategory.CohomologyIn

universe u

/- Lemma 48.33.2: compact-support duality commutes with open restriction.
Both horizontal maps are the same canonical normalized duality family of
Lemma 48.33.1, evaluated independently on each scheme. The right vertical
map includes the constructed proper-refinement transport of compact support
and the trace-normalized change of dualizing object. -/

