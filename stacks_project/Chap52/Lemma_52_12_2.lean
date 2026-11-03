/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.AssociatedPoints
public import ReasLib.Topology.Specialization.Dimension
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.AffineAlgebraizationSetup

universe u

/- Lemma 52.12.2. Under the associated-point local dimension bound, completeness, canonical
dualizing-complex existence, and the Serre-or-dimension alternative, the canonical comparison
from neighborhood sections to the inverse limit of global quotient sections is bijective. -/

