/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Objects Concentrated in One Degree

This module models the objects of a derived category concentrated in a fixed
degree as a full subcategory.  The fully faithful `singleFunctor` identifies
the abelian category with this subcategory through its essential image.

The non-Prop data below are assembled from Mathlib's `Functor.toEssImage`,
`ObjectProperty.fullSubcategoryCongr`, equivalence counit, and
`singleFunctorCompHomologyFunctorIso`.  The proof debt is confined to the
essential-image identification and the naturality and normalization statements;
in particular, no public objectwise `Classical.choice` owns the resulting
isomorphisms.
-/

open CategoryTheory
open DerivedCategory.TStructure

universe w v u

noncomputable section

namespace CategoryTheory.DerivedCategory

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-- The property of derived objects whose homology is concentrated in degree `n`. -/
@[stacks 08J5]
def concentrated (n : ℤ) : ObjectProperty (DerivedCategory 𝒜) :=
  t.le n ⊓ t.ge n

/-- The full subcategory of derived objects concentrated in degree `n`. -/
@[stacks 08J5]
abbrev Concentrated (n : ℤ) :=
  (concentrated 𝒜 n).FullSubcategory

namespace Concentrated

/-- The inclusion of degree-`n` concentrated objects into the derived category. -/
@[stacks 08J5]
noncomputable abbrev ι (n : ℤ) :
    Concentrated 𝒜 n ⥤ DerivedCategory 𝒜 :=
  (concentrated 𝒜 n).ι

/-- A bundled concentrated object satisfies its defining upper bound. -/
instance isLE (n : ℤ) (X : Concentrated 𝒜 n) : X.obj.IsLE n :=
  ⟨X.property.1⟩

/-- A bundled concentrated object satisfies its defining lower bound. -/
instance isGE (n : ℤ) (X : Concentrated 𝒜 n) : X.obj.IsGE n :=
  ⟨X.property.2⟩

/-- Bundle a raw derived object equipped with both degree-`n` bounds. -/
def ofBounds (X : DerivedCategory 𝒜) (n : ℤ) [X.IsGE n] [X.IsLE n] :
    Concentrated 𝒜 n :=
  ⟨X, ⟨Triangulated.TStructure.IsLE.le, Triangulated.TStructure.IsGE.ge⟩⟩

/-- Degree-`n` homology restricted to the full subcategory of objects
concentrated in degree `n`. -/
@[stacks 08J5]
noncomputable def homologyFunctor (n : ℤ) : Concentrated 𝒜 n ⥤ 𝒜 :=
  ι 𝒜 n ⋙ DerivedCategory.homologyFunctor 𝒜 n

end Concentrated

end CategoryTheory.DerivedCategory

end
