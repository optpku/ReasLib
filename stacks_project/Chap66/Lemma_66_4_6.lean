/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
import StacksCheckRecall

/-!
# Unique functorial topology on points of algebraic spaces

Let `S` be a scheme. The sets of points of algebraic spaces over `S` carry a unique
family of topologies such that schemes recover their usual topology along the
identification of Lemma 66.4.2, every morphism of algebraic spaces is continuous on
points, and every étale morphism from a scheme is continuous and open on points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Topology

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 66.4.6: there is a unique compatible family of topologies on algebraic-space points. -/

end AlgebraicGeometry.AlgebraicSpace
