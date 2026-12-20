/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Representatives
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.TwoStep
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageFiltration
public import ReasLib.CategoryTheory.Subobject.Quotient
public import Mathlib.CategoryTheory.Abelian.CommSq

/-!
# Spectral Sequences of Filtered Differential Objects

This file gives the reusable association API for the spectral sequence of a filtered
differential object.  A page presentation records the explicit quotients `Zᵣ/Bᵣ` and the
induced differentials on every finite page.  An association additionally records the zeroth-page
comparison with the associated graded differential object, from which the usual first-page
comparison is derived.

In particular, zeroth-page data alone is deliberately not an association predicate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory
namespace HomologicalComplex.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) (ComplexShape.refl PUnit.{1}))

namespace Page.Representative

/-- The page-`r` cycle representative of a filtered differential object in filtration degree
`p`. -/
@[stacks 012C "finite-page cycle representative"]
abbrev cycle (r : ℕ) (p : ℤ) : Subobject ((K.X PUnit.unit).X) :=
  (differential K).cycleRepresentative r p

/-- The strict part of the page-cycle representative, before adjoining the filtration-negligible
summand in degree `p + 1`. -/
@[stacks 012C "strict finite-page cycle representative"]
abbrev strictCycle (r : ℕ) (p : ℤ) : Subobject ((K.X PUnit.unit).X) :=
  FilteredObject.Hom.Page.strictCycle (differential K) r p

/-- The page-`r` boundary representative of a filtered differential object in filtration degree
`p`. -/
@[stacks 012C "finite-page boundary representative"]
abbrev boundary (r : ℕ) (p : ℤ) : Subobject ((K.X PUnit.unit).X) :=
  (differential K).boundaryRepresentative r p

/-- The explicit page entry attached to a filtered differential object, represented canonically
as `Zᵣ / (Bᵣ ⊓ Zᵣ)`. The theorem `boundary_le_cycle` identifies this with the textbook quotient
`Zᵣ / Bᵣ` without making the object depend on an unfinished proof. -/
@[stacks 012C "finite-page quotient representative"]
noncomputable abbrev quotient (r : ℕ) (p : ℤ) : C :=
  FilteredObject.Hom.Page.quotient (differential K) (differential K) r p

/-- The canonical quotient map from the cycle representative to
`Page.Representative.quotient K r p`. -/
@[stacks 012C "finite-page quotient projection"]
noncomputable abbrev toQuotient (r : ℕ) (p : ℤ) :
    (cycle K r p : C) ⟶ quotient K r p :=
  FilteredObject.Hom.Page.toQuotient (differential K) (differential K) r p

end Page.Representative

variable {E : SpectralSequence C (fun r ↦ ComplexShape.up' (r : ℤ)) 0}

namespace Page.Differential

/-- A page differential is represented on strict cycles when its quotient action is induced by
the filtered differential after discarding the filtration-negligible source summand.  The
argument is stated with the local page representatives, which are definitionally the generic
pair quotients for the unique differential object. -/
@[stacks 012C "strict-cycle representation of a finite-page differential"]
def IsRepresented (r : ℕ) (p : ℤ)
    (δ : Page.Representative.quotient K r p ⟶ Page.Representative.quotient K r (p + r)) : Prop :=
  FilteredObject.Hom.Page.Differential.IsRepresented
    (f0 := differential K) (f1 := differential K) (f2 := differential K) r p δ

/-- Transport a page differential through chosen `Page.Representative.quotient` presentations. -/
@[stacks 012C "transported finite-page differential"]
noncomputable def transport
    (e : ∀ (r : ℕ) (p : ℤ),
      (E.page r).X p ≅ Page.Representative.quotient K r p)
    (r : ℕ) (p : ℤ) :
    Page.Representative.quotient K r p ⟶
      Page.Representative.quotient K r (p + r) :=
  (e r p).inv ≫ (E.page r).d p (p + r) ≫ (e r (p + r)).hom

end Page.Differential

/-- A morphism between explicit page representatives is induced by a morphism of filtered
differential objects when its unique component induces the corresponding generic map of a
composable filtered pair. -/
@[stacks 012C "finite-page morphism inducedness"]
def Page.Map.IsInduced
    {K L : HomologicalComplex (FilteredObject C ℤᵒᵖ) (ComplexShape.refl PUnit.{1})}
    (α : K ⟶ L) (r : ℕ) (p : ℤ)
    (γ : Page.Representative.quotient K r p ⟶ Page.Representative.quotient L r p) : Prop :=
  FilteredObject.Hom.Page.Map.IsInduced
    (f0 := differential K) (f1 := differential K)
    (g0 := differential L) (g1 := differential L)
    (α.f PUnit.unit) r p γ

/-- Chosen page-entry presentations identify every page differential through the strict-cycle
quotient representation of the filtered differential. -/
@[stacks 012C "strict-cycle finite-page representative presentation condition"]
def Page.IsRepresentation
    (e : ∀ (r : ℕ) (p : ℤ),
      (E.page r).X p ≅ Page.Representative.quotient K r p) : Prop :=
  ∀ (r : ℕ) (p : ℤ),
    Page.Differential.IsRepresented K r p
      (Page.Differential.transport K e r p)

/-- A chosen all-page presentation of a spectral sequence by
`Page.Representative.quotient` objects of a filtered differential object. -/
@[stacks 012C "all-page presentation of a filtered differential spectral sequence"]
structure Page.Presentation
    (E : SpectralSequence C (fun r ↦ ComplexShape.up' (r : ℤ)) 0) where
  /-- The chosen identification of every page entry with its explicit quotient. -/
  pageIso : ∀ (r : ℕ) (p : ℤ),
    (E.page r).X p ≅ Page.Representative.quotient K r p
  /-- Under the chosen identifications, every page differential has the strict-cycle quotient
  representation of `K.d`. -/
  isRepresentation : Page.IsRepresentation K pageIso

/-- The property that a spectral sequence admits an all-page presentation by the explicit
quotients `Zᵣ/Bᵣ`. -/
@[stacks 012C "existence of an all-page filtered differential presentation"]
def Page.HasPresentation
    (E : SpectralSequence C (fun r ↦ ComplexShape.up' (r : ℤ)) 0) : Prop :=
  Nonempty (Page.Presentation K E)

/-! ## Zeroth-page comparison -/

/-- Forgetting the zeroth page views a spectral sequence of filtered differential objects as one
starting at page one. -/
@[stacks 012F "page-one presentation of a filtered differential spectral sequence"]
abbrev Page.One.tail
    (E : SpectralSequence C (fun r ↦ ComplexShape.up' (r : ℤ)) 0) :
    SpectralSequence C (fun r ↦ ComplexShape.up' (r : ℤ)) 1 :=
  SpectralSequence.Page.One.ofZero E

end HomologicalComplex.Filtered
end CategoryTheory
