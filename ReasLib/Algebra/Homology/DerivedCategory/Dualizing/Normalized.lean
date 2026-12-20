/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding

/-!
# Normalized dualizing complexes

Let `A` be a Noetherian local ring with residue field `k`, viewed as a complex
concentrated in degree zero. Relative to a chosen closed monoidal structure on
the derived category of `A`-modules, `IsNormalizedDualizingComplex` requires
that `K` be dualizing and that the derived internal Hom from `k` to `K`
be isomorphic to `k`. The residue field thus fixes the cohomological
normalization.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]

/-- A normalized dualizing complex is dualizing and has residue-field derived internal Hom
isomorphic to the residue field concentrated in degree zero. -/
structure IsNormalizedDualizingComplex
    (K : DerivedCategory (ModuleCat.{u} A))
    (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A))) : Prop where
  /-- The underlying complex is dualizing. -/
  isDualizingComplex : K.IsDualizingComplex H
  /-- The derived internal Hom from the residue field recovers the residue field in degree zero. -/
  residueFieldRHom :
    Nonempty
      (((MonoidalClosed.ihomOf H
        (ModuleCat.single0 (ModuleCat.of A (IsLocalRing.ResidueField A)))).obj K) ≅
          ModuleCat.single0 (ModuleCat.of A (IsLocalRing.ResidueField A)))

namespace IsNormalizedDualizingComplex

end IsNormalizedDualizingComplex

end CategoryTheory.DerivedCategory
