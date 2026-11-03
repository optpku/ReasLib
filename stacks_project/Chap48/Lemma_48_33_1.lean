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

/- Lemma 48.33.1: canonical compact-support duality over a field, normalized
by the structure sheaf under upper shriek. The actual horizontal isomorphism
is functorial in the bounded coherent complex and preserves the weak dual
and compact-support inverse-limit topologies. -/

