/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pushforward.GeometricFibres
public import stacks_project.Chap67.Lemma_67_48_6_Reduced
public import stacks_project.Chap75.Lemma_75_26_7_StructureSheaf
public import stacks_project.Chap76.Theorem_76_36_4_Stein_factorization_Noetherian_case_GeometricallyConnected

/-!
# Reduced geometric fibres and structure-sheaf pushforward

A morphism of algebraic spaces has reduced geometric fibres when every
geometric fibre is a reduced algebraic space. Combined with connectedness of
geometric fibres, properness yields fibrewise bijectivity of `k → Γ(X_k, 𝒪_{X_k})`,
and with flatness and finite presentation the canonical map `𝒪_Y ⟶ f_* 𝒪_X` is an
isomorphism, including after arbitrary base change.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

#check (AlgebraicGeometry.AlgebraicSpace.Hom.HasReducedGeometricFibres :
  ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S}, (X ⟶ Y) → Prop)

#check (AlgebraicGeometry.AlgebraicSpace.Hom.hasReducedGeometricFibres_iff :
  ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y),
    Hom.HasReducedGeometricFibres f ↔
      ∀ ybar : GeometricPoint Y, IsReduced (fieldFiber f ybar.toFieldValuedPoint))

