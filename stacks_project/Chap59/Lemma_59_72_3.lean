/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Decomposition
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom

universe u

/- Lemma 59.72.3 (1): after a surjective affine base change, a quasi-finite finitely
presented morphism of affine schemes contains a thickening that is finite etale over the
new base. -/

/- Lemma 59.72.3 (2): a quasi-finite finitely presented morphism of affine schemes admits
a finite stratification by affine constructible locally closed subschemes and finite locally
free surjective covers on which the reduced base change is a finite coproduct of the reduced
base. -/

