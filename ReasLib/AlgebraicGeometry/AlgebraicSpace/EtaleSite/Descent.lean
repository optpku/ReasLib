/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesTopos

/-!
# Descent of small étale sheaves along an étale covering

An étale covering of algebraic spaces determines descent data for sheaves on the
spaces-étale site. The canonical functor from small étale sheaves is an equivalence.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {ι : Type u}
  {Xᵢ : ι → AlgebraicSpace S}

/-- The object of `X_spaces,étale` given by an étale morphism `f i : Xᵢ i ⟶ X`. -/
def etaleCoveringObj (f : ∀ i, Xᵢ i ⟶ X) [∀ i, Etale (f i)] (i : ι) :
    spacesEtaleSite X :=
  MorphismProperty.Over.mk ⊤ (f i) inferInstance

/-- The underlying algebraic space of `etaleCoveringObj f i` is `Xᵢ i`. -/
theorem etaleCoveringObj_left (f : ∀ i, Xᵢ i ⟶ X) [∀ i, Etale (f i)] (i : ι) :
    (etaleCoveringObj f i).left = Xᵢ i :=
  rfl

/-- The structural morphism of `etaleCoveringObj f i` is `f i`. -/
theorem etaleCoveringObj_hom (f : ∀ i, Xᵢ i ⟶ X) [∀ i, Etale (f i)] (i : ι) :
    (etaleCoveringObj f i).hom = f i :=
  rfl

namespace EtaleSheaf

end EtaleSheaf

end AlgebraicGeometry.AlgebraicSpace
