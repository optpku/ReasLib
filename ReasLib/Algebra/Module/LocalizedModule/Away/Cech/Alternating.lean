/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.CechNerve
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Extended alternating Cech complexes of principal localizations

This module defines the ordinary alternating Cech complex attached to the canonical family of
principal localizations, its degree-zero augmentation, and the resulting extended complex.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology

universe u v

namespace LocalizedModule.Away.Cech.Alternating

variable {R : Type u} [CommRing R]
variable {r : ℕ}

/-- The ordinary alternating Cech complex of an `R`-module for a finite family of principal
localizations. -/
@[stacks 0G6G "ordinary alternating Cech complex"]
abbrev complex (f : Fin r → R) (M : Type (max u v))
    [AddCommGroup M] [Module R M] :
    CochainComplex (ModuleCat.{max u v} R) ℕ :=
  (alternatingCofaceMapComplex (ModuleCat.{max u v} R)).obj
    ((Arrow.mk (ModuleCat.ofHom (LocalizedModule.Away.Cech.familyMap M f))).cechConerve)

/-- The degree-zero map from an `R`-module into its ordinary alternating Cech complex. -/
@[stacks 0G6G "degree-zero alternating Cech augmentation map"]
abbrev augmentationMap
    (f : Fin r → R) (M : Type (max u v)) [AddCommGroup M] [Module R M] :
    ModuleCat.of R M ⟶ (complex f M).X 0 :=
  (Arrow.mk (ModuleCat.ofHom (LocalizedModule.Away.Cech.familyMap M f))).augmentedCechConerve.hom.app
    (SimplexCategory.mk 0)

end LocalizedModule.Away.Cech.Alternating

end
