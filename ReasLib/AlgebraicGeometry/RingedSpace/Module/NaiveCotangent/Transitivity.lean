/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Transitivity
public import ReasLib.Algebra.Homology.CochainComplex.MappingCone.SixTerm
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.SourceChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Derivation.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transitivity for naive cotangent complexes of ringed spaces

This is the ringed-space specialization of naive-cotangent transitivity.  Its public inputs are
only a composable pair of morphisms; inverse images of structure sheaves and module pullback are
kept behind the canonical ringed-space API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.NaiveCotangent

variable {X Y Z : RingedSpace.{u}}

namespace Pullback

end Pullback

namespace Tower

/-- The iterated inverse image `f⁻¹(g⁻¹ 𝒪_Z)` on `X`. -/
noncomputable abbrev source (f : X ⟶ Y) (g : Y ⟶ Z) :=
  (TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj
    ((TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base).obj Z.sheaf)

/-- The inverse image `f⁻¹ 𝒪_Y` on `X`. -/
noncomputable abbrev middle (f : X ⟶ Y) :=
  (TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj Y.sheaf

/-- The pulled-back structure map `f⁻¹(g⁻¹ 𝒪_Z) ⟶ f⁻¹ 𝒪_Y`. -/
noncomputable abbrev first (f : X ⟶ Y) (g : Y ⟶ Z) :
    source f g ⟶ middle f :=
  RingedSpace.Hom.StructureSheaf.pullbackMap f g

/-- The inverse-image structure map `f⁻¹ 𝒪_Y ⟶ 𝒪_X`. -/
noncomputable abbrev second (f : X ⟶ Y) : middle f ⟶ X.sheaf :=
  RingedSpace.Hom.inverseImageStructureSheafHomComm f

/-- The composite map `f⁻¹(g⁻¹ 𝒪_Z) ⟶ 𝒪_X`. -/
noncomputable abbrev composite (f : X ⟶ Y) (g : Y ⟶ Z) :
    source f g ⟶ X.sheaf :=
  first f g ≫ second f

/-- The canonical comparison `f⁻¹(g⁻¹ 𝒪_Z) ≅ (f ≫ g)⁻¹ 𝒪_Z`. -/
@[stacks 03D6 "composition of inverse-image coefficient sheaves"]
noncomputable abbrev sourceIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    source f g ≅
      (TopCat.Sheaf.pullback CommRingCat.{u} (f ≫ g).hom.base).obj Z.sheaf :=
  RingedSpace.Hom.StructureSheaf.compIso f g

end Tower

namespace Pullback

end Pullback

namespace Transitivity

end Transitivity

end AlgebraicGeometry.RingedSpace.NaiveCotangent
