/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.QuasiCompact.Sheaf
import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Sites.GlobalSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Filtered colimits and global sections on a site

This file owns the quasi-compact test-set criterion ensuring that global sections commute with
filtered colimits.  It is independent of module sheaves and textbook chapter facades.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open CategoryTheory.Sheaf

noncomputable section

universe u v w

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasWeakSheafify J (Type (max u v))]
variable {I : Type w} [Category.{max u v} I]

/-- A quasi-compact test set lifts locally surjective maps to the terminal sheaf through one of
its elements, and each member has quasi-compact self-product. -/
@[mk_iff isQuasiCompactTestSet_iff]
class IsQuasiCompactTestSet (S : Set (Sheaf J (Type (max u v)))) : Prop where
  /-- A locally surjective map to the terminal sheaf can be tested after a locally surjective
  map from one member of the test set. -/
  lift_terminal
      {F : Sheaf J (Type (max u v))}
      (hF : IsLocallySurjective (terminal.from F)) :
      ∃ K : Sheaf J (Type (max u v)), K ∈ S ∧ ∃ κ : K ⟶ F,
        IsLocallySurjective (κ ≫ terminal.from F)
  /-- The self-product of every member of the test set is quasi-compact. -/
  quasiCompact_selfProduct
      {K : Sheaf J (Type (max u v))} (hK : K ∈ S) :
      (K ⨯ K).IsQuasiCompactObject

namespace QuasiCompact

/-- The site-level hypothesis that there is a quasi-compact test set for global sections. -/
@[stacks 0GMR "test-set hypothesis"]
class HasTestSet : Prop where
  /-- A set of sheaves satisfying the quasi-compact test-set criterion. -/
  exists_testSet :
    ∃ S : Set (Sheaf J (Type (max u v))), IsQuasiCompactTestSet J S

end QuasiCompact

namespace Sheaf.FilteredColimit
namespace GlobalSections

/-- The canonical comparison from the filtered colimit of global sections to the global
sections of the colimit sheaf. -/
noncomputable abbrev comparison
    (F : I ⥤ Sheaf J (Type (max u v)))
    [HasColimit F]
    [HasColimit (F ⋙ Sheaf.Γ J (Type (max u v)))] :=
  colimit.post F (Sheaf.Γ J (Type (max u v)))

variable [Small.{max u v} I] [IsFiltered I]

end GlobalSections
end Sheaf.FilteredColimit

section InstanceSynthesis

variable [QuasiCompact.HasTestSet J]

end InstanceSynthesis

/- Data and axiom audit (mathlib 4.32): `GlobalSections.comparison` is the canonical
`colimit.post` morphism and introduces no selected witness or deferred proof field. -/

end CategoryTheory.GrothendieckTopology
