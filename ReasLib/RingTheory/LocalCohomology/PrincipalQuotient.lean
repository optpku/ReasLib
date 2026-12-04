/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Catenary.Universally
public import ReasLib.RingTheory.FormalFiber.CohenMacaulay
public import ReasLib.RingTheory.FormalFiber.PRing
public import ReasLib.RingTheory.Ideal.Localization
public import ReasLib.RingTheory.Depth.Localization
public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.Algebra.Regular.Defs


/-!
# Local cohomology and principal quotients

This module collects local cohomology and regularity of elements together with
localization of ideals and depth at primes. The public imports also provide universal
catenarity and conditions on the fibers of local completion, including
Cohen–Macaulayness.
-/

@[expose] public section

open CategoryTheory
open scoped ENat

noncomputable section

universe u

namespace Module.LocalCohomology

end Module.LocalCohomology

end
