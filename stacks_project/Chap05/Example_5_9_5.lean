/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Compactness.ClosedPoints
public import ReasLib.Topology.Order.LowerSet.PNat
public import ReasLib.AlgebraicGeometry.Noetherian.ClosedPoints
import StacksCheckRecall

@[expose] public section

universe u

/-!
# Example 5.9.5

The Noetherian closed-point theorem and the lower-set topology on positive
integers are reusable support API. The non-realizability conclusion is the
direct scheme specialization of their closed-point obstruction.
-/

/- Example 5.9.5 (1): every nonempty Kolmogorov Noetherian space has a closed point. -/

/- Example 5.9.5 (2): lower-set opens on positive integers have the initial-segment form. -/

/- Example 5.9.5 (3): positive integers with the lower-set topology are locally Noetherian. -/

/- Example 5.9.5 (4): positive integers with the lower-set topology have no closed points. -/

/- Example 5.9.5 (5): the positive integers with the lower-set topology are not homeomorphic to
the underlying topological space of a locally Noetherian scheme. -/

