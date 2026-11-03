/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.GenericPoint
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
universe u

/- 58.10.6.1: for an irreducible scheme X, take its actual generic point,
residue field and separable closure. The canonical Galois identification
followed by the generic-point inclusion induces the displayed homomorphism. -/

#check (AlgebraicGeometry.Scheme.genericPointFundamentalMap :
  (X : Scheme.{u}) → [IrreducibleSpace X] →
    ContinuousMonoidHom
      (fundamentalGroup (separableClosurePoint (X.residueField (genericPoint X))))
      (fundamentalGroup (geometricGenericPoint X)))

