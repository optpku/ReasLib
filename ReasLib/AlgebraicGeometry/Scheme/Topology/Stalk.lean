/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Topology.JacobsonSpace
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pointwise topology of spectra of local rings

This file exposes pointwise readouts of Mathlib's canonical map from the spectrum of a scheme
stalk.  The underlying set equality remains owned by `Scheme.range_fromSpecStalk`.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
