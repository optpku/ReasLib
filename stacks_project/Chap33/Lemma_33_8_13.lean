/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.IrreducibleComponents.FixedPoints

@[expose] public section

open CategoryTheory

universe u

/- The opposite-Galois action on irreducible components is induced by the corresponding
base-change automorphism. -/

/- Lemma 33.8.13: the fixed irreducible components after base change to a separable closure are
exactly the pullbacks of geometrically irreducible components over the base field. -/

/- The comparison equivalence associated to a compatible embedding of separable closures
intertwines the opposite-Galois actions through restriction. -/

