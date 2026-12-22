/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.StrictlyPerfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.CategoryTheory.DerivedCategory.InjectiveAmplitude
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Finite separated open covers for relative duality

For a scheme morphism `f : X ⟶ S`, a `FiniteSeparatedOpenCover f` is a
chosen finite family of opens covering `X` such that each open subscheme is
separated over `S`. The constructor `FiniteSeparatedOpenCover.ofFamily`
packages an indexed family together with its covering and separatedness
conditions. This is cover data for constructions with normalized dualizing
complexes.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A chosen finite open cover of `X` whose members are separated over `S`. -/
structure FiniteSeparatedOpenCover {S X : Scheme.{u}} (f : X ⟶ S) where
  /-- The type indexing the chosen cover. -/
  index : Type u
  /-- The chosen cover has finitely many members. -/
  finiteIndex : Finite index
  /-- The open subschemes in the chosen cover. -/
  opens : index → X.Opens
  /-- The chosen opens cover `X`. -/
  iSup_opens : iSup opens = ⊤
  /-- Each member of the cover is separated over `S`. -/
  isSeparated (i : index) : IsSeparated ((opens i).ι ≫ f)

namespace FiniteSeparatedOpenCover

/-- Construct a finite separated open cover from an explicitly indexed family. -/
def ofFamily {S X : Scheme.{u}} (f : X ⟶ S) (ι : Type u) [Finite ι]
    (U : ι → X.Opens) (hU : iSup U = ⊤)
    (hSeparated : ∀ i, IsSeparated ((U i).ι ≫ f)) :
    FiniteSeparatedOpenCover f :=
  { index := ι
    finiteIndex := inferInstance
    opens := U
    iSup_opens := hU
    isSeparated := hSeparated }

end FiniteSeparatedOpenCover

namespace ExceptionalInverseImageSetup

end ExceptionalInverseImageSetup

namespace NormalizedDualizingComplexOnCover

end NormalizedDualizingComplexOnCover

namespace NormalizedDualizingComplexOnCover

end NormalizedDualizingComplexOnCover

end AlgebraicGeometry.Scheme.Hom
