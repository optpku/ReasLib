/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalDeformation
import StacksCheckRecall

/-!
# Infinitesimal and tangent functors of a deformation object

Under the strong Rim-Schlessinger condition, infinitesimal automorphisms and
lift classes define linear functors, with comparison isomorphisms and tangent actions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open AlgebraicGeometry.GroupoidsOver

universe u

/- Lemma 98.21.2 (1). Infinitesimal automorphisms of trivial deformations form an
A-linear functor. For every square-zero S-algebra thickening with kernel I
and every lift x', its value at I is isomorphic to the relative infinitesimal
automorphisms of x'. -/

/- Lemma 98.21.2 (2). Isomorphism classes of lifts to trivial square-zero
extensions form an A-linear tangent functor. Its value at the kernel of any
square-zero S-algebra thickening acts on lift classes, simply transitively
when that set is nonempty. The quotient of lifts lies in Type (u + 1). -/

