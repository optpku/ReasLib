/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalDeformation.AlgebraicSpace.TangentExt

/-! # Infinitesimal automorphisms and tangent space of algebraic-space deformations -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped AlgebraicGeometry.AlgebraicSpace DerivedExt

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (X : AlgebraicSpace (Spec (CommRingCat.of k)))

/- Lemma 93.11.3 (1). Infinitesimal automorphisms identify with Ext⁰ of the naive
cotangent complex with structure-module coefficients. -/

/- Lemma 93.11.3 (2). Ext⁰ of the naive cotangent complex identifies with morphisms
from the sheaf of differentials, in the canonical Hom → Ext⁰ orientation. -/

/- Lemma 93.11.3 (3). Morphisms from the sheaf of differentials identify with
relative derivations of the actual residue structure morphism. -/

/- Lemma 93.11.3 (4). Tangent classes identify with Ext¹ of the naive cotangent
complex with structure-module coefficients. -/

