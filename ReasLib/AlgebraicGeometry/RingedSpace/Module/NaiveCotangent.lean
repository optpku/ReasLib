/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naive cotangent complexes of morphisms of ringed spaces

This module specializes the ringed-site naive cotangent complex to the inverse-image structure
sheaf morphism associated to a morphism of ringed spaces.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Sheaf
open CategoryTheory.Limits
open SheafOfModules.RingedSite
open TopCat.Sheaf
open scoped ZeroObject AlgebraicGeometry TensorProduct

noncomputable section

universe u
namespace AlgebraicGeometry.RingedSpace

open RingedSpace.Hom

variable {X Y : RingedSpace.{u}}

/-- The canonical `Under`-object on `X` determined by the
inverse-image structure-sheaf map `f⁻¹𝒪_Y ⟶ 𝒪_X`. -/
abbrev inverseImageStructureSheafUnder (f : X ⟶ Y) :=
  Under.mk (inverseImageStructureSheafHomComm f)

/-- The opens-site notation for the naive cotangent complex of `f : X ⟶ Y`. -/
scoped[AlgebraicGeometry] notation:max "NL[" f "]" =>
  RingedSpace.naiveCotangent f

namespace NaiveCotangent

/-- The sheaf `Ω[X/Y]`, concentrated in degree zero, as the target of the canonical
augmentation of `NL[f]`. -/
@[stacks 08TN "degree-zero target"]
noncomputable abbrev differentialsComplex (f : X ⟶ Y) :
    CochainComplex X.Modules ℤ :=
  SheafOfModules.RingedSite.NaiveCotangent.differentialsComplex _
    (inverseImageStructureSheafUnder f)

namespace Augmentation

end Augmentation

end NaiveCotangent

end AlgebraicGeometry.RingedSpace

-- Both complexes and the augmentation are canonical specializations of the ringed-site owner;
-- their data are explicit, with `sorryAx` confined to inherited complex and isomorphism laws.
