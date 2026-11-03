/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent.Good
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.SchematicLocus.Good
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidueField.Morphism.OpenSubspace
import StacksCheckRecall

/-!
# Residue fields of a good algebraic space

In Situation 82.2.1, a good algebraic space over a quasi-separated base has a
representing monomorphism from the spectrum of a field at every point, a dense
open subscheme, and residue fields agreeing along that open immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Remark 82.7.2 (1): every point of a good algebraic space is represented by a
monomorphism from the spectrum of a field. This field is its residue field. -/

-- Monomorphic field-valued representatives of the same point are uniquely isomorphic.

/- Remark 82.7.2 (2): a good algebraic space contains a dense open subscheme. -/

/- Remark 82.7.2 (3): at a point of an open scheme subspace, the residue field
agrees with that of the ambient good algebraic space. -/

