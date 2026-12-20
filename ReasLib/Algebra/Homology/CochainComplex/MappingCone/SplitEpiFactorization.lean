/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone

@[expose] public section

/-!
# Split-epimorphic mapping-cocone factorizations

This leaf is the dual companion of `SplitMonoFactorization`.  The construction is deliberately
owned by the mapping-cocone object rather than by a chapter: it can be used for arbitrary
preadditive categories with binary biproducts and for any cochain map `α`.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open HomologicalComplex

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {K L : CochainComplex C ℤ}

namespace SplitEpiFactorization

/-- The canonical middle complex for a split-epimorphic factorization of `α : K ⟶ L`. -/
@[stacks 0642 "split-epimorphic mapping-cocone factorization object"]
abbrev obj (K L : CochainComplex C ℤ) : CochainComplex C ℤ :=
  K ⊞ mappingCocone (𝟙 L)

/-- The canonical map from the split-epimorphic factorization object to the target. -/
@[stacks 0642 "split-epimorphic factorization map"]
abbrev desc (α : K ⟶ L) : obj K L ⟶ L :=
  biprod.desc α (mappingCocone.fst (𝟙 L))

/-- The projection from the split-epimorphic factorization object to its source summand. -/
@[stacks 0642 "split-epimorphic factorization projection"]
abbrev projection (K L : CochainComplex C ℤ) : obj K L ⟶ K :=
  biprod.fst

/-- The section of the split-epimorphic factorization projection. -/
@[stacks 0642 "split-epimorphic factorization section"]
abbrev section_ (K L : CochainComplex C ℤ) :
    K ⟶ obj K L :=
  biprod.inl

/-- The shifted mapping-cone map underlying a map of identity mapping-cocones. -/
@[stacks 0642 "map of identity mapping-cocones"]
noncomputable def coconeMapRaw
    {L₁ L₂ : CochainComplex C ℤ} (b : L₁ ⟶ L₂) :
    (mappingCone (𝟙 L₁))⟦(-1 : ℤ)⟧ ⟶ (mappingCone (𝟙 L₂))⟦(-1 : ℤ)⟧ :=
  (CochainComplex.shiftFunctor C (-1)).map
    (X := mappingCone (𝟙 L₁)) (Y := mappingCone (𝟙 L₂))
    ((mappingCone.map (𝟙 L₁) (𝟙 L₂) b b
      ((Category.id_comp b).trans (Category.comp_id b).symm)) :
      mappingCone (𝟙 L₁) ⟶ mappingCone (𝟙 L₂))

/-- The map between identity mapping-cocones induced by a map of their underlying complexes. -/
@[stacks 0642 "map of identity mapping-cocones"]
noncomputable abbrev coconeMap
    {L₁ L₂ : CochainComplex C ℤ} (b : L₁ ⟶ L₂) :
    mappingCocone (𝟙 L₁) ⟶ mappingCocone (𝟙 L₂) :=
  coconeMapRaw b

/-- Maps of the source and target induce a map between split-epimorphic factorization objects. -/
@[stacks 0642 "split-epimorphic factorization map"]
noncomputable def map
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) :
    obj K₁ L₁ ⟶ obj K₂ L₂ :=
  biprod.map a (coconeMap b)

end SplitEpiFactorization

end CochainComplex
