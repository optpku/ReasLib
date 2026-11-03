/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Sober
import StacksCheckRecall

/-!
# Sobriety of Zariski locally quasi-separated algebraic spaces

The space of points of a Zariski locally quasi-separated algebraic space is sober
in the sense of Topology, Definition 5.8.6, i.e. both Kolmogorov and quasi-sober.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 66.15.1: let `S` be a scheme. Let `X` be a Zariski locally quasi-separated
algebraic space over `S`. Then the topological space `Points X` is sober. -/

/- Lemma 66.15.1: the point space of a Zariski locally quasi-separated algebraic space is
Kolmogorov. -/

/- Lemma 66.15.1: the point space of a Zariski locally quasi-separated algebraic space is
quasi-sober. -/

/- Lemma 66.15.1: every irreducible closed subset of the point space has a unique generic point. -/

end AlgebraicGeometry.AlgebraicSpace
