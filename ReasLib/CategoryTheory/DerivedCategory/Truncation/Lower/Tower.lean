/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.CategoryTheory.Triangulated.TStructure.TruncGE.Sequence

@[expose] public section

/-!
# The Lower Derived-Truncation Tower

For a derived object `K`, this leaf owns the canonical sequential inverse
system `n ↦ τ≥(-n) K`, its transition maps, and the canonical maps from `K`
to its stages. It uses the canonical derived-category `t`-structure and does
not select a product or a derived-limit presentation.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Triangulated.TStructure.TruncGE
open DerivedCategory.TStructure

universe w v u

namespace CategoryTheory.DerivedCategory.Truncation.Lower

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-- The integer indexing the `n`th lower derived truncation. -/
@[stacks 0H72]
abbrev index (n : ℕ) : ℤ :=
  -(n : ℤ)

/-- The `n`th stage `τ≥(-n) K` of the lower
derived-truncation tower. -/
@[stacks 0H72]
noncomputable abbrev stage (K : DerivedCategory 𝒜) (n : ℕ) :
    DerivedCategory 𝒜 :=
  Sequence.stage t K index n

/-- The transition morphism from the successor lower
truncation stage to the preceding stage. -/
@[stacks 0H72]
noncomputable abbrev step (K : DerivedCategory 𝒜) (n : ℕ) :
    stage K (n + 1) ⟶ stage K n :=
  Sequence.step t K index
    (fun _ _ h ↦ neg_le_neg (Int.ofNat_le_ofNat_of_le h)) n

/-- The sequential inverse system `n ↦ τ≥(-n) K` in the
derived category. -/
@[stacks 0H72]
noncomputable def tower (K : DerivedCategory 𝒜) :
    SequentialInverseSystem (DerivedCategory 𝒜) :=
  Sequence.ofAntitone t K index
    (fun _ _ h ↦ neg_le_neg (Int.ofNat_le_ofNat_of_le h))

/-- The canonical map from `K` to the `n`th stage of its lower
derived-truncation tower. -/
@[stacks 0H72]
noncomputable abbrev toStage (K : DerivedCategory 𝒜) (n : ℕ) :
    K ⟶ (tower K).obj (op n) :=
  (t.truncGEπ (index n)).app K

end CategoryTheory.DerivedCategory.Truncation.Lower
