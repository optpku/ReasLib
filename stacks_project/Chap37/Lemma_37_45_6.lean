/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.QuasiFinite.NonzeroSection
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 37.45.6: a nonzero global function on the source of a flat, locally finitely
presented, locally quasi-finite morphism remains nonzero over suitable opens and factors
through a positive finite biproduct of a quasi-coherent subsheaf of the structure sheaf. -/

