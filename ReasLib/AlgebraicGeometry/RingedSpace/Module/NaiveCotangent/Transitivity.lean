/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.PullbackCoefficients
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

namespace Tower

/-- The iterated inverse image `f⁻¹(g⁻¹ 𝒪_Z)` on `X`. -/
noncomputable abbrev source (f : X ⟶ Y) (g : Y ⟶ Z) :=
  (TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj
    (RingedSpace.pullbackCoefficients g)

run_cmd do
  Mathlib.CrossRef.addTagEntry ``AlgebraicGeometry.RingedSpace.Hom.StructureSheaf.compIso .stacks "03D6"
    "composition of inverse-image coefficient sheaves"

end Tower

end AlgebraicGeometry.RingedSpace.NaiveCotangent
