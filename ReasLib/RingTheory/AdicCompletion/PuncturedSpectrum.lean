/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.Basic
public import ReasLib.RingTheory.Henselian.Henselization.Completion
import Mathlib.Tactic.CrossRefAttribute

/-!
# Punctured spectra of henselizations and completions

Disconnectedness of the punctured spectrum is unchanged when passing between a henselization of a
Noetherian local ring and its maximal-ideal completion.

@stack 0C2C
-/

@[expose] public section

open IsLocalRing

universe u v

namespace IsHenselizationOf.Completion

-- Proof strategy: compare idempotent decompositions of the two punctured spectra through the
-- henselization-to-completion map; faithful flatness and the local comparison identify their
-- clopen decompositions, hence preconnectedness.

end IsHenselizationOf.Completion
