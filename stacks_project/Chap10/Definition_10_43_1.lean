/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Nilpotent.GeometricallyReduced.TensorProduct
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
import StacksCheckRecall

@[expose] public section

/-!
# Geometrically Reduced Algebras

Definition 10.43.1 is a canonical recall.  The ring-level owner is
`Algebra.IsGeometricallyReduced`; its field-base tensor criteria are owned by
`ReasLib.RingTheory.Nilpotent.GeometricallyReduced.TensorProduct`, while the affine-scheme
view lives in ReasLib.

@stack 030S
-/

/- Definition 10.43.1 (Tag 030S): the canonical notion of a geometrically reduced
`k`-algebra is `Algebra.IsGeometricallyReduced`. -/
@[stacks 030S]
#check @Algebra.IsGeometricallyReduced
@[stacks 030S "field characterization"]
#check @Algebra.isGeometricallyReduced_field_iff

