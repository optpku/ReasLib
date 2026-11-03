/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ResidueFieldTrdeg.Jacobson

/-!
# Residue-field transcendence degree of finite-type points over Jacobson targets

A locally finite-type morphism of algebraic spaces into an étale-locally
Jacobson target has residue-field transcendence degree 0 at finite-type points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 67.33.4: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. If `f` is locally of finite type, `Y` is Jacobson
in the étale-local sense, and `x` is a finite-type point of `X`,
then `residueFieldTrdegAt f x = 0`. -/

