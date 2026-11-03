/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Purity.FiniteSupport
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 38.17.2 (1): for a separated finite-type morphism `f : X ⟶ S` and a finite-type
quasi-coherent module `F` whose support on every fibre is finite, relative purity,
finiteness of the scheme-theoretic support over `S`, and universal relative purity are
equivalent. -/

/- Lemma 38.17.2 (2): under a quasi-finite separated morphism,
the source scheme is pure relative to the base exactly when the morphism is finite. -/

