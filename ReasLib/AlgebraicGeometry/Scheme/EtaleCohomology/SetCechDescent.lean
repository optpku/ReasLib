/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.EtaleCohomology.CechDescent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionsPullback
public import ReasLib.CategoryTheory.Limits.Shapes.Equalizer

/-!
# Čech descent data for étale sheaves of sets

For a morphism `f : X ⟶ Y` with Čech nerve, this module defines the
inverse images of a set-valued étale sheaf along the projections to `Y`,
their direct images back to `Y`, and the corresponding adjunction units.
It also describes inverse image along the simplex operators and identifies
global sections of each direct image with sections of the inverse image
over the pullback of the identity object of the small étale site of `Y`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [finiteMorphism : IsFinite f] [surjectiveMorphism : Surjective f]
variable [(Arrow.mk f).HasCechNerve]
variable [HasWeakSheafify Y.smallEtaleTopology (Type u)]
variable [∀ n : ℕ, HasWeakSheafify (finiteCechScheme f n).smallEtaleTopology (Type u)]
variable [∀ P : Y.Etaleᵒᵖ ⥤ Type u, ∀ n : ℕ,
  (smallEtalePullback (finiteCechMap f n)).op.HasLeftKanExtension P]
variable [∀ n m : ℕ, ∀ P : (finiteCechScheme f n).Etaleᵒᵖ ⥤ Type u,
  ∀ α : ⦋n⦌ ⟶ ⦋m⦌,
    (smallEtalePullback (finiteCechNerve_map f α)).op.HasLeftKanExtension P]
variable (G : Sheaf Y.smallEtaleTopology (Type u))

/-- Inverse image `f_n^{-1} G` of an étale sheaf of sets along a Čech-nerve projection. -/
abbrev finiteCechSetInverseImage (n : ℕ) :
    Sheaf (finiteCechScheme f n).smallEtaleTopology (Type u) :=
  (Sheaf.smallEtaleInverseImage (finiteCechMap f n) (Type u)).obj G

/-- The sheaf `f_{n,*} f_n^{-1} G` on `Y_étale`. -/
abbrev finiteCechSetSheaf (n : ℕ) :
    Sheaf Y.smallEtaleTopology (Type u) :=
  ((smallEtalePullback (finiteCechMap f n)).sheafPushforwardContinuous (Type u)
      Y.smallEtaleTopology (finiteCechScheme f n).smallEtaleTopology).obj
    (finiteCechSetInverseImage f G n)

/-- The adjunction unit `G ⟶ f_{n,*} f_n^{-1} G`. -/
abbrev finiteCechSet_unit (n : ℕ) :
    G ⟶ finiteCechSetSheaf f G n :=
  ((smallEtalePullback (finiteCechMap f n)).sheafAdjunctionContinuous (Type u)
      Y.smallEtaleTopology (finiteCechScheme f n).smallEtaleTopology).unit.app G

/-- Sequential inverse image along a Čech-nerve operator. -/
abbrev finiteCechSetInverseImage_comp {n m : SimplexCategory} (α : n ⟶ m) :
    Sheaf (finiteCechScheme f m.len).smallEtaleTopology (Type u) :=
  (Sheaf.smallEtaleInverseImage (finiteCechNerve_map f α) (Type u)).obj
    (finiteCechSetInverseImage f G n.len)

/-- Identification of `Γ(Y, f_{n,*} f_n^{-1} G)` with sections of `f_n^{-1} G`
at the pullback of the identity étale object of `Y`. -/
abbrev finiteCechSet_pushforwardSectionsIso (n : ℕ) :
    etaleGlobalSections (finiteCechSetSheaf f G n) ≅
      etalePullbackIdentitySections (finiteCechMap f n) G :=
  (smallEtalePullback (finiteCechMap f n)).sheafPushforwardContinuousObjObjIso (Type u)
    (finiteCechSetInverseImage f G n)
    (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)

include finiteMorphism surjectiveMorphism

end AlgebraicGeometry.Scheme.Etale

end
