/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
public import ReasLib.AlgebraicTopology.SimplicialSet.DeltaOne.Endpoint
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import ReasLib.CategoryTheory.MorphismProperty.LiftingProperty.Splitting

/-!
@stack 08NS

# Trivial Kan fibrations are homotopy equivalences

Lifting against all boundary inclusions supplies a section and a simplicial-cylinder homotopy,
and therefore a simplicial homotopy equivalence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory Simplicial

universe u

namespace SSet.modelCategoryQuillen.I

namespace rlp

variable {X Y : SSet.{u}} {f : X ⟶ Y}

/-- The split-epimorphism structure selected from the initial-object lifting problem of a trivial
Kan fibration. -/
@[stacks 08NS "chosen splitting of a trivial Kan fibration"]
noncomputable def splitEpi (hf : I.rlp f) : SplitEpi f := by
  have hMono : Mono (initial.to Y) := by
    let e := initialIsoIsInitial (SSet.Subcomplex.isInitialBot (X := Y))
    have he : e.hom ≫ (⊥ : Y.Subcomplex).ι = initial.to Y :=
      initialIsInitial.hom_ext _ _
    rw [← he]
    infer_instance
  exact ((SSet.rlp_monomorphisms.symm.le f hf) (initial.to Y)
    ((MorphismProperty.monomorphisms.iff _).2 hMono)).splitEpi

/-- The section chosen from the initial-object lifting square of a trivial Kan fibration. -/
@[stacks 08NS "chosen section of a trivial Kan fibration"]
noncomputable def sectionMap (hf : I.rlp f) : Y ⟶ X :=
  (splitEpi hf).section_

end rlp

end SSet.modelCategoryQuillen.I
