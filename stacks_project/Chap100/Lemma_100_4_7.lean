/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology
public import stacks_project.Chap100.Lemma_100_4_7_Topology

/-!
# Unique functorial topology on points of algebraic stacks

Let `S` be a scheme. The sets of points of algebraic stacks over `S` carry a unique
family of topologies such that every 1-morphism of algebraic stacks is continuous
on points, and every flat locally-of-finite-presentation 1-morphism from an
algebraic space is continuous and open on points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Topology

open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 100.4.7 (1): the canonical topology makes every morphism of algebraic
stacks continuous and every flat locally-of-finite-presentation morphism from
an algebraic space continuous and open on points. -/

/- Lemma 100.4.7 (2): these continuity and openness properties uniquely determine
the family of topologies on algebraic-stack points. -/

end AlgebraicGeometry.AlgebraicStack
