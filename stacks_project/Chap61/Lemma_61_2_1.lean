/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Spectral.Split
import StacksCheckRecall

/-!
# Lemma 61.2.1

A spectral space has finite pairwise disjoint clopen refinements of every
open cover if and only if the canonical map from closed points to connected
components is bijective. Unique closed-point specialization with a closed
set of closed points is a sufficient condition.
-/

@[expose] public section

open Set Topology

universe u

/- Lemma 61.2.1 (1): for a spectral space `X`, every open cover of `X` admits a
finite pairwise disjoint clopen decomposition refinement if and only if
`ConnectedComponents.fromClosedPoints : closedPoints X → ConnectedComponents X`
is bijective. -/

/- Lemma 61.2.1 (2): if `X` is spectral, `closedPoints X` is closed, and every
point of `X` specializes to a unique closed point, then
`ConnectedComponents.fromClosedPoints` is bijective. -/

