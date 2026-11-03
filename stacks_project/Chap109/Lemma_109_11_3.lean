/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Restrict
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.GeometricallyReducedConnected.Genus

/-!
# Geometrically reduced and connected curves of a given genus
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

/- Lemma 109.11.3 (1): The geometrically reduced connected dimension-one locus
decomposes into clopen genus loci under every cartesian morphism of families. -/

/- Lemma 109.11.3 (2): Membership is characterized by reduced, connected geometric
fibres of dimension one and a first higher direct image locally free of rank g. -/

/- Lemma 109.11.3 (3): For a proper scheme of dimension at most one over a field,
membership is characterized by geometric reducedness, geometric connectedness,
dimension one, and genus g. -/

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
