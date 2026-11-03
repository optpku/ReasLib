/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsoOverClosedPoints.PointBlowupSequence
import StacksCheckRecall

/-!
# Equivalence of point-blowup factorizations under family excision
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u v

/- Lemma 89.4.2: Under elementary étale family excision, a morphism factors
into closed-point blowups over the selected closed points if and only if
each coordinate factors into closed-point blowups over its distinguished point. -/

