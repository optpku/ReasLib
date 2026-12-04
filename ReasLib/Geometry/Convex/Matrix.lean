/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Geometry.Convex.Matrix.DoublyStochastic
public import ReasLib.Geometry.Convex.Matrix.Spectahedron

/-!
# Convex sets of matrices

This module reexports the doubly stochastic matrix and spectahedron interfaces.
These cover convex sets of matrices defined by nonnegativity with unit row and
column sums, and by positive semidefiniteness with affine constraints,
respectively.
-/

@[expose] public section

