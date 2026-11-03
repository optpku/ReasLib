/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.TensorComparison

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalClosed
open DerivedCategory.TStructure
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat

noncomputable section

universe u

/- Lemma 48.2.4 (1): if `K` has bounded-above coherent cohomology, `L` has
bounded-below coherent cohomology, and `M` affine locally has finite injective dimension,
then the canonical map `RHom(L, M) ⊗ᴸ K ⟶ RHom(RHom(K, L), M)` is an isomorphism. -/

/- Lemma 48.2.4 (2): if `K` and `L` have bounded coherent cohomology,
`RHom(L, M)` has finite Tor dimension, and `L` and `M` affine locally have finite injective
dimension, then the canonical map `RHom(L, M) ⊗ᴸ K ⟶ RHom(RHom(K, L), M)` is an
isomorphism. -/

