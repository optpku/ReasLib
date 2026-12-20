/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Naive Cotangent Complexes of Algebra Presentations

@stack 07BN

This leaf owns the two-term chain-complex model attached to an algebra
presentation, its functorial chain maps, and the presentation-independence
homotopy data.  It is independent of any textbook chapter or chosen class of
presentations.
-/

open CategoryTheory
open CategoryTheory.Limits

universe u v w x

noncomputable section

namespace Algebra.Extension.NaiveCotangent

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The degree-one module of the naive cotangent complex, represented by a
universe lift of the conormal module of a presentation. -/
abbrev Lift (P : Extension.{w} R S) :=
  ULift.{v, w} P.Cotangent

/-- The canonical linear equivalence from the lifted conormal module to the
conormal module itself. -/
noncomputable abbrev liftEquiv (P : Extension.{w} R S) :
    Lift P ≃ₗ[S] P.Cotangent :=
  ULift.moduleEquiv

/-- A map from a presentation's cotangent space into its lifted conormal module.  This is the
degree-lowering datum used by contracting homotopies of naive cotangent complexes. -/
noncomputable def liftCotangentSpaceMap
    (P : Extension.{w} R S) (f : P.CotangentSpace →ₗ[S] P.Cotangent) :
    P.CotangentSpace →ₗ[S] Lift P :=
  (liftEquiv P).symm.toLinearMap ∘ₗ f

section Map

variable {R' : Type x} [CommRing R'] [Algebra R' S]
variable [Algebra R R'] [IsScalarTower R R' S]

/-- The map between lifted conormal modules induced by a morphism of algebra
presentations. -/
noncomputable def liftMap
    {P : Extension.{w} R S} {Q : Extension.{w} R' S} (f : P.Hom Q) :
    Lift P →ₗ[S] Lift Q :=
  (liftEquiv Q).symm.toLinearMap ∘ₗ Cotangent.map f ∘ₗ (liftEquiv P).toLinearMap

end Map

/-- The degree-shifting map used to homotope chain maps arising from two
presentation morphisms. -/
noncomputable def liftHomotopyMap
    {P Q : Extension.{w} R S} (f g : P.Hom Q) :
    P.CotangentSpace →ₗ[S] Lift Q :=
  (liftEquiv Q).symm.toLinearMap ∘ₗ f.sub g

/-- The two-term naive cotangent chain complex of an algebra presentation has
degree-one term `Lift P`, degree-zero term `P.CotangentSpace`, and differential
given by the canonical cotangent map. -/
@[stacks 07BN "naive cotangent complex of an algebra presentation"]
noncomputable def complex (P : Extension.{w} R S) :
    ChainComplex (ModuleCat.{max v w} S) ℕ :=
  ChainComplex.mk'
    (ModuleCat.of.{max v w} S P.CotangentSpace)
    (ModuleCat.of.{max v w} S (Lift P))
    (ModuleCat.ofHom (P.cotangentComplex ∘ₗ (liftEquiv P).toLinearMap))
    (fun {_ _} _ => ⟨ModuleCat.of.{max v w} S PUnit, 0, CategoryTheory.Limits.zero_comp⟩)

/-- The degree-zero component of the naive cotangent complex is the cotangent
space of the presentation. -/
noncomputable def componentZeroIso (P : Extension.{w} R S) :
    (complex P).X 0 ≅ ModuleCat.of.{max v w} S P.CotangentSpace :=
  Iso.refl _

/-- The degree-one component of the naive cotangent complex is the lifted
conormal module of the presentation. -/
noncomputable def componentOneIso (P : Extension.{w} R S) :
    (complex P).X 1 ≅ ModuleCat.of.{max v w} S (Lift P) :=
  Iso.refl _

/-- The components of the naive cotangent complex in degrees at least two are
canonically the zero `S`-module. -/
noncomputable def componentSuccSuccIsoUnit
    (P : Extension.{w} R S) (i : ℕ) :
    (complex P).X (i + 2) ≅ ModuleCat.of.{max v w} S PUnit :=
  ChainComplex.mk'XIso
    (ModuleCat.of.{max v w} S P.CotangentSpace)
    (ModuleCat.of.{max v w} S (Lift P))
    (ModuleCat.ofHom (P.cotangentComplex ∘ₗ (liftEquiv P).toLinearMap))
    (fun {_ _} _ => ⟨ModuleCat.of.{max v w} S PUnit, 0, CategoryTheory.Limits.zero_comp⟩)
    i

section ChainMap

variable {R' : Type x} [CommRing R'] [Algebra R' S]
variable [Algebra R R'] [IsScalarTower R R' S]

end ChainMap

/-- The degree-one homotopy data relating the chain maps induced by two
parallel presentation morphisms. -/
noncomputable def chainHomotopyHom
    {P Q : Extension.{w} R S} (f g : P.Hom Q)
    (i j : ℕ) (_ : (ComplexShape.down ℕ).Rel j i) :
    ((complex P).X i ⟶ (complex Q).X j) := by
  rcases i with _ | i
  · rcases j with _ | j
    · exact 0
    · cases j with
      | zero => exact ModuleCat.ofHom (liftHomotopyMap f g)
      | succ j => exact 0
  · exact 0

section Generators

variable {ι ι' : Type w}

end Generators

end Algebra.Extension.NaiveCotangent
