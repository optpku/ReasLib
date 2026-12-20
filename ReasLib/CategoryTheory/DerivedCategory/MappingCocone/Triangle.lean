/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Comparison triangles for mapping cocones

The canonical mapping-cocone triangle is often presented after replacing its first term by a
quasi-isomorphic complex.  This leaf owns that replacement generically in an abelian category;
site-specific Mayer--Vietoris files only instantiate it with section complexes.
-/

open CategoryTheory CategoryTheory.Pretriangulated
open CochainComplex

universe w v u

namespace CategoryTheory.DerivedCategory.MappingCocone

variable {C : Type u} [Category.{v} C]

section

variable [Preadditive C]

end

section

variable [Abelian C] [HasDerivedCategory.{w} C]

/-- The derived triangle obtained by replacing the first term of the mapping-cocone triangle by a
complex whose image is isomorphic to the mapping cocone. -/
noncomputable def triangleOfComparison
    {IX IZY IE : CochainComplex C ℤ} (β : IZY ⟶ IE) (c : IX ⟶ mappingCocone β)
    [IsIso (DerivedCategory.Q.map c)] :
    Triangle (DerivedCategory C) :=
  Triangle.mk
    (DerivedCategory.Q.map (c ≫ mappingCocone.fst β))
    (DerivedCategory.Q.map β)
    ((DerivedCategory.Q.mapTriangle.obj (mappingCocone.triangle β)).mor₃ ≫
      (asIso (DerivedCategory.Q.map c)).inv⟦(1 : ℤ)⟧')

/-- Two comparison complexes mapping isomorphically to the same mapping cocone are canonically
isomorphic in the derived category. -/
noncomputable def comparisonIso
    {IX₁ IX₂ IZY IE : CochainComplex C ℤ} (β : IZY ⟶ IE)
    (c₁ : IX₁ ⟶ mappingCocone β) (c₂ : IX₂ ⟶ mappingCocone β)
    [IsIso (DerivedCategory.Q.map c₁)] [IsIso (DerivedCategory.Q.map c₂)] :
    DerivedCategory.Q.obj IX₁ ≅ DerivedCategory.Q.obj IX₂ :=
  (asIso (DerivedCategory.Q.map c₁)) ≪≫ (asIso (DerivedCategory.Q.map c₂)).symm

end

end CategoryTheory.DerivedCategory.MappingCocone

end
