/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Connected.Basic
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.StrictHenselization

/-!
# Connectedness and punctured spectra

This module collects the topology of connected spaces and the construction of the punctured
spectrum as the complement of the closed point of a local spectrum. It also re-exports module
depth, defined using regular sequences, and the ordinary and strict henselizations of local rings.
-/

@[expose] public section

open scoped ENat

universe u v

namespace AlgebraicGeometry.PuncturedSpectrum

end AlgebraicGeometry.PuncturedSpectrum
