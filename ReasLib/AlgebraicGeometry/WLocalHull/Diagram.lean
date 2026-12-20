/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.WLocalHull.WLocalization
public import ReasLib.AlgebraicGeometry.WLocalHull.Stage

/-!
# Inverse systems of finite-stage affine schemes

The directed poset of finite subsets of a ring `A` indexes the inverse systems
`X_E = Spec(A_E)` and `Z_E = Spec(Γ(Z_E))`, using the stage algebras and
transition maps already owned by `Algebra.WLocalHull`.
-/

/-!
## Transitions of finite vanishing-pattern spectra

Refinement of finite subsets induces contravariant morphisms of stage spectra
preserving their distinguished closed loci.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace Algebra.WLocalHull

variable {A : Type u} [CommRing A]

/-- The affine scheme morphism induced by the canonical algebra transition
associated to refinement of finite subsets. -/
@[stacks 0972]
noncomputable def spectrumMap {E₁ E₂ : Finset A} (h : E₁ ⊆ E₂) :
    spectrum A E₂ ⟶ spectrum A E₁ :=
  Spec.map (CommRingCat.ofHom (stageMap A h))

/-- The scheme transition is the spectrum map of the finite-stage ring transition. -/
theorem spectrumMap_eq {E₁ E₂ : Finset A} (h : E₁ ⊆ E₂) :
    spectrumMap h = Spec.map (CommRingCat.ofHom (stageMap A h)) :=
  rfl

end Algebra.WLocalHull

end

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry CommRingCat
open Algebra.WLocalHull

noncomputable section

universe u

namespace AlgebraicGeometry.WLocal.Construction

variable (A : Type u) [CommRing A]

/-- The vanishing ideal of a restricted pattern is contained in that of the
finer pattern. -/
theorem span_le_of_restrict {E F : Finset A} (h : E ⊆ F) (q : Pattern A F) :
    (Pattern.restrict A E q).span ≤ q.span := by
  classical
  apply Ideal.span_mono
  intro element element_mem
  simp only [Pattern.restrict, Finset.mem_coe, Finset.mem_sdiff,
    Finset.mem_inter] at element_mem ⊢
  exact ⟨h element_mem.1, fun pattern_mem ↦ element_mem.2 ⟨element_mem.1, pattern_mem⟩⟩

/-- The image of the restricted standard-open generator is a unit on the finer
closed stratum. -/
theorem isUnit_closedComponent {E F : Finset A} (h : E ⊆ F) (q : Pattern A F) :
    IsUnit
      (((algebraMap (A ⧸ q.span) (stratumSections A q.elem q.span)).comp
          (Ideal.Quotient.factor (span_le_of_restrict A h q)))
        (Ideal.Quotient.mk (Pattern.restrict A E q).span (Pattern.restrict A E q).elem)) := by
  classical
  have generator_dvd : (Pattern.restrict A E q).elem ∣ q.elem :=
    Finset.prod_dvd_prod_of_subset (E ∩ q.1) q.1 (fun element ↦ element)
      Finset.inter_subset_right
  change IsUnit (algebraMap (A ⧸ q.span) (stratumSections A q.elem q.span)
    (Ideal.Quotient.mk q.span (Pattern.restrict A E q).elem))
  exact IsLocalization.Away.isUnit_of_dvd (Ideal.Quotient.mk q.span q.elem)
    (map_dvd (Ideal.Quotient.mk q.span) generator_dvd)

/-- The transition map of closed-stratum sections associated to
`Z(E'₂, E''₂) ⊆ Z(E'₁, E''₁)`. -/
def closedComponentMap {E F : Finset A} (h : E ⊆ F) (q : Pattern A F) :
    stratumSections A (Pattern.restrict A E q).elem (Pattern.restrict A E q).span →+*
      stratumSections A q.elem q.span :=
  IsLocalization.Away.lift
    (Ideal.Quotient.mk (Pattern.restrict A E q).span (Pattern.restrict A E q).elem)
    (isUnit_closedComponent A h q)

/-- Projection from a closed-stage algebra onto a vanishing-pattern factor. -/
def closedStage.eval {E : Finset A} (p : Pattern A E) :
    closedStage A E →+* stratumSections A p.elem p.span :=
  Pi.evalRingHom (fun q : Pattern A E ↦ stratumSections A q.elem q.span) p

/-- The transition map `Γ(Z_E) ⟶ Γ(Z_F)` of closed-stage algebras for `E ⊆ F`. -/
def closedMap {E F : Finset A} (h : E ⊆ F) :
    closedStage A E →+* closedStage A F :=
  RingHom.pi fun q =>
    (closedComponentMap A h q).comp (closedStage.eval A (Pattern.restrict A E q))

end AlgebraicGeometry.WLocal.Construction
