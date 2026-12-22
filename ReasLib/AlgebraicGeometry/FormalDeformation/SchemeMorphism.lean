/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber

/-!
# Flat scheme morphisms over Artinian local algebras

Objects are scheme morphisms whose source and target are flat over an Artinian
local algebra. Morphisms consist of a base algebra map and contravariant scheme
maps forming two cartesian squares. The projection is cofibered in groupoids,
and its residue-object slices give deformation categories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

universe u

noncomputable section

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace FlatSchemeMorphismCat

variable {Λ k}

/-- The spectrum of the carrier of an Artinian local algebra. -/
abbrev specObj (A : ArtinianLocalAlgCat Λ k) : Scheme.{u} :=
  Spec (CommRingCat.of A.carrier)

end FlatSchemeMorphismCat

/-- Scheme morphisms over an Artinian local algebra with flat source and target. -/
def FlatSchemeMorphismCat :=
  Σ base : ArtinianLocalAlgCat Λ k, Σ source : Scheme.{u}, Σ target : Scheme.{u},
    Σ hom : source ⟶ target, Σ sourceOver : source ⟶ FlatSchemeMorphismCat.specObj base,
      {targetOver : target ⟶ FlatSchemeMorphismCat.specObj base //
        hom ≫ targetOver = sourceOver ∧
          AlgebraicGeometry.Flat sourceOver ∧ AlgebraicGeometry.Flat targetOver}

namespace FlatSchemeMorphismCat

variable {Λ k}

/-- The base Artinian local algebra of a flat scheme morphism. -/
abbrev base (P : FlatSchemeMorphismCat Λ k) : ArtinianLocalAlgCat Λ k := P.1

/-- The source scheme of a flat scheme morphism. -/
abbrev source (P : FlatSchemeMorphismCat Λ k) : Scheme.{u} := P.2.1

/-- The target scheme of a flat scheme morphism. -/
abbrev target (P : FlatSchemeMorphismCat Λ k) : Scheme.{u} := P.2.2.1

/-- The underlying scheme morphism of an object. -/
abbrev hom (P : FlatSchemeMorphismCat Λ k) : P.source ⟶ P.target := P.2.2.2.1

/-- The structure map of the source scheme to the base spectrum. -/
abbrev sourceOver (P : FlatSchemeMorphismCat Λ k) : P.source ⟶ specObj P.base :=
  P.2.2.2.2.1

/-- The structure map of the target scheme to the base spectrum. -/
abbrev targetOver (P : FlatSchemeMorphismCat Λ k) : P.target ⟶ specObj P.base :=
  P.2.2.2.2.2.1

/-- The underlying scheme morphism commutes with the structure maps. -/
abbrev isOver (P : FlatSchemeMorphismCat Λ k) : P.hom ≫ P.targetOver = P.sourceOver :=
  P.2.2.2.2.2.2.1

/-- The source structure map of a flat scheme morphism is flat. -/
instance sourceFlat (P : FlatSchemeMorphismCat Λ k) : AlgebraicGeometry.Flat P.sourceOver :=
  P.2.2.2.2.2.2.2.1

/-- The target structure map of a flat scheme morphism is flat. -/
instance targetFlat (P : FlatSchemeMorphismCat Λ k) : AlgebraicGeometry.Flat P.targetOver :=
  P.2.2.2.2.2.2.2.2

/-- Bundle a scheme morphism over an Artinian local algebra with flat structure maps. -/
def of (A : ArtinianLocalAlgCat Λ k) (X Y : Scheme.{u}) (schemeMap : X ⟶ Y)
    (sourceOver : X ⟶ specObj A) (targetOver : Y ⟶ specObj A)
    (isOver : schemeMap ≫ targetOver = sourceOver)
    [sourceFlat : AlgebraicGeometry.Flat sourceOver]
    [targetFlat : AlgebraicGeometry.Flat targetOver] : FlatSchemeMorphismCat Λ k :=
  ⟨A, X, Y, schemeMap, sourceOver, targetOver, isOver, sourceFlat, targetFlat⟩

namespace Hom

end Hom

section Forget

variable (Λ k)

end Forget

end FlatSchemeMorphismCat
