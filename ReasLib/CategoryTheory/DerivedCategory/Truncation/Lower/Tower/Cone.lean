/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Tower
public import ReasLib.CategoryTheory.Triangulated.TStructure.TruncGE.Sequence.Cone

@[expose] public section

/-!
# Canonical Cones over the Lower Derived-Truncation Tower

The canonical projections `K ⟶ τ≥(-n) K` assemble naturally into a morphism
of inverse systems and into a cone over the lower derived-truncation tower.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Triangulated.TStructure.TruncGE
open DerivedCategory.TStructure

universe w v u

namespace CategoryTheory.DerivedCategory.Truncation.Lower

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-- Stacks 0H72: the canonical morphism from the constant inverse system at
`K` to its lower derived-truncation tower. -/
@[stacks 0H72]
noncomputable def toTower (K : DerivedCategory 𝒜) :
    (Functor.const ℕᵒᵖ).obj K ⟶ tower K :=
  Sequence.πApp t K index
    (fun _ _ h ↦ neg_le_neg (Int.ofNat_le_ofNat_of_le h))

/-- Stacks 0H72: the canonical cone from a derived object to its lower
derived-truncation tower. -/
@[stacks 0H72]
noncomputable def cone (K : DerivedCategory 𝒜) : Cone (tower K) :=
  Sequence.cone t K index
    (fun _ _ h ↦ neg_le_neg (Int.ofNat_le_ofNat_of_le h))

end CategoryTheory.DerivedCategory.Truncation.Lower
