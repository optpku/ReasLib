/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalCohomology.Gorenstein
public import ReasLib.RingTheory.Catenary.Universally
public import ReasLib.RingTheory.FormalFiber.CohenMacaulay
public import ReasLib.RingTheory.FormalFiber.PRing
public import ReasLib.RingTheory.FormalFiber.Serre

/-!
# Formal fibers and local cohomology

This module re-exports the local cohomology imports for Gorenstein rings and
the theory of universally catenary rings. It also exposes the `P`-ring
condition on fibers of completed local rings, along with Cohen–Macaulayness
and Serre's condition `(S_n)` as properties of formal fibers.
-/

@[expose] public section

open CategoryTheory
open scoped ENat

universe u

namespace Module.LocalCohomology

end Module.LocalCohomology
