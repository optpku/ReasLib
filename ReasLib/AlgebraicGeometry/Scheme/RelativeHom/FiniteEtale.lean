/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale
public import ReasLib.AlgebraicGeometry.Scheme.RelativeHom.Presheaf

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

local instance : (finiteEtaleMorphism : MorphismProperty Scheme.{u}).ContainsIdentities where
  id_mem X := by
    change IsFinite (𝟙 X) ∧ Etale (𝟙 X)
    exact ⟨MorphismProperty.id_mem (@IsFinite : MorphismProperty Scheme.{u}) X, inferInstance⟩

/-- The identity morphism of a scheme, regarded as a finite étale object over that scheme. -/
noncomputable def finiteEtaleTerminal (X : Scheme.{u}) : FiniteEtale X :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) (finiteEtaleMorphism.id_mem X)

/-- The identity finite étale object is terminal among finite étale objects over its base. -/
noncomputable def finiteEtaleTerminal_isTerminal (X : Scheme.{u}) :
    IsTerminal (finiteEtaleTerminal X) :=
  MorphismProperty.Over.mkIdTerminal finiteEtaleMorphism X

end AlgebraicGeometry.Scheme
