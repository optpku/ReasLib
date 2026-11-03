/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NonvanishingLocus
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections.Open
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme
public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Pseudo-divisors on schemes

A pseudo-divisor consists of an invertible module, a closed support, and a nowhere-vanishing
section on the complement of that support.
-/

@[expose] public section

open CategoryTheory Opposite Set Topology

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace PseudoDivisor

end PseudoDivisor

end AlgebraicGeometry.Scheme
