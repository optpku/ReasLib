/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidScheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Stalk

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

/- Lemma 40.10.8 (1): every local ring of the arrow scheme has a unique minimal prime ideal. -/

/- Lemma 40.10.8 (2): exactly one irreducible component of the arrow scheme contains the
identity point. -/

/- Lemma 40.10.8 (3): every irreducible component containing the identity point is
geometrically irreducible for the field structure induced by the source map. -/

/- Lemma 40.10.8 (4): every irreducible component containing the identity point is
geometrically irreducible for the field structure induced by the target map. -/

