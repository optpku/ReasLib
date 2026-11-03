/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.BaseChange.InternalHom.TorIndependence
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.Hom
open CategoryTheory.Limits CategoryTheory.MonoidalClosed
open DerivedCategory.TStructure CategoryTheory.DerivedCategory

universe u

/- Lemma 75.20.5 (1): for a Tor-independent cartesian square of qcqs algebraic spaces
over `g : Spec B ⟶ Spec A`, the canonical derived internal-Hom base-change map
`RHom_X(M, K) ⊗^L_A B ⟶ RHom_{X'}(L(g')^* M, L(g')^* K)` in `D(B)` is an isomorphism
when `M` is perfect and `K` lies in `D_QCoh(X)`. -/

/- Lemma 75.20.5 (2): for a Tor-independent cartesian square of qcqs algebraic spaces
over `g : Spec B ⟶ Spec A`, the same canonical map in `D(B)` is an isomorphism when
`M` is pseudo-coherent, `K` lies in `D_QCoh^+(X)`, and `B` has finite Tor dimension
over `A`. -/

