/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.IndZariski
public import ReasLib.Topology.ConnectedComponents.Pullback
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.CrossRefAttribute

/-!
# Connected components and ind-Zariski ring maps

This module re-exports ind-Zariski ring maps, the Zariski topology on prime
spectra, and the theory of clopen sets and connected components. It also
re-exports the construction of pulling back the quotient map from a space to
its space of connected components along a continuous map.
-/

@[expose] public section

universe u v

open PrimeSpectrum

namespace RingHom.IndZariski

end RingHom.IndZariski
