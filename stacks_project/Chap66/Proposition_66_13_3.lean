/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.SchematicLocus.ZariskiLocallyQuasiSeparated
import StacksCheckRecall

/-!
# Dense schematic locus of Zariski locally quasi-separated algebraic spaces

If an algebraic space is Zariski locally quasi-separated, then its schematic
locus is a dense open subspace which is a scheme and contains every
codimension-zero point.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Proposition 66.13.3: A Zariski locally quasi-separated algebraic space has
a dense open subspace which is a scheme and contains every codimension-zero
point. -/

