/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.IndZariski.ConnectedComponents
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Ind-Zariski maps and profinite topology

This module re-exports the ind-Zariski connected-components interface, which
brings together ind-Zariski ring maps, pullbacks of connected components,
and the Zariski topology on prime spectra. It also re-exports Mathlib's
notions of total disconnectedness, homeomorphism, and Hausdorff separation.
-/

@[expose] public section

universe u v

open PrimeSpectrum

namespace RingHom.IndZariski

end RingHom.IndZariski
