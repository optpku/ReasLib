/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
import StacksCheckRecall

@[expose] public section

/-!
# Definition 29.7.1

The scheme-theoretic closure and scheme-theoretic density API is maintained in
`ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure`.
-/

universe u

variable {X Y : AlgebraicGeometry.Scheme.{u}} (U V : X.Opens)

/- Definition 29.7.1: The scheme-theoretic closure of an open subscheme is the
scheme-theoretic image of its inclusion, and scheme-theoretic density means
that every relative closure has bottom defining ideal. -/

#check
  (AlgebraicGeometry.Scheme.Hom.ker :
    (X ⟶ Y) → Y.IdealSheafData)

#check
  (AlgebraicGeometry.Scheme.Hom.image :
    (X ⟶ Y) → AlgebraicGeometry.Scheme.{u})

#check
  (AlgebraicGeometry.IsSchemeTheoreticallyDominant :
    (X ⟶ Y) → Prop)

#check
  (AlgebraicGeometry.schemeTheoreticClosureIdeal U : X.IdealSheafData)

#check
  (AlgebraicGeometry.schemeTheoreticClosure U : AlgebraicGeometry.Scheme.{u})

#check
  (AlgebraicGeometry.schemeTheoreticClosureι U :
    AlgebraicGeometry.schemeTheoreticClosure U ⟶ X)

#check
  (AlgebraicGeometry.schemeTheoreticClosureInIdeal U V : V.toScheme.IdealSheafData)

#check
  (AlgebraicGeometry.schemeTheoreticClosureIn U V : AlgebraicGeometry.Scheme.{u})

#check
  (AlgebraicGeometry.schemeTheoreticClosureInι U V :
    AlgebraicGeometry.schemeTheoreticClosureIn U V ⟶ V)

#check
  (AlgebraicGeometry.schemeTheoreticallyDense U : Prop)

