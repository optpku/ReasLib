/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Bound
public import ReasLib.AlgebraicGeometry.Crystalline.Base
public import ReasLib.AlgebraicGeometry.Crystalline.StructureSheaf.Small
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Crystal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.KrullDimension

/-!
# Dimension bounds and crystalline cohomology

This module brings together sheaf cohomology, crystals of modules and the small
crystalline structure sheaf imports with the geometry of finitely presented
morphisms. The embedding dimension bound on a morphism is a uniform upper
bound on the residue-field dimensions of its relative tangent spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom SheafOfModules

universe u v

namespace AlgebraicGeometry.Scheme.Crystalline

variable {p : ℕ} [Fact p.Prime] (B : Base.{u} p)
    [Unique B.ideal.subscheme] [FinitePresentation B.sourceToClosed]

end AlgebraicGeometry.Scheme.Crystalline
