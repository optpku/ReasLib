/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Basic
public import ReasLib.AlgebraicGeometry.FormalSpectrum.PowerStages
public import ReasLib.RingTheory.Topology.Adic.Complete

/-!
# Adic* and Noetherian affine formal algebraic spaces

Both `IsAdicStarAffine` and `IsNoetherianAffine` express that a presheaf over a
base scheme is a directed colimit of the affine thickenings
`Spec (A ⧸ I^(n+1))` for an ideal of definition `I` in an adic ring `A`.
The adic* condition requires `I` to be finitely generated. The Noetherian
condition requires `A` to be Noetherian. The corresponding `spec` and `iff`
lemmas give the existence and characterization of these presentations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AffineFormalAlgebraicSpace

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

/-- An affine formal space is adic* if it has a compatible quotient-power presentation
by a finitely generated ideal of definition in an adic ring. -/
@[mk_iff] class IsAdicStarAffine {S : Scheme.{u}}
    (X : (Over S)ᵒᵖ ⥤ Type u) : Prop where
  /-- An adic ring and its canonical quotient-power diagram present the formal space. -/
  exists_adicStar :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A)
      (_ : TopologicalRing.IsAdicRing A) (I : Ideal A) (_ : I.FG)
      (_ : TopologicalRing.Ideal.IsIdealOfDefinition I)
      (structureHom : Spec (.of A) ⟶ S),
        IsDirectedAffineThickeningColimit (powerThickenings structureHom I) X

/-- An affine formal space is Noetherian if it has a compatible quotient-power
presentation by an ideal of definition in an adic Noetherian ring. -/
@[mk_iff] class IsNoetherianAffine {S : Scheme.{u}}
    (X : (Over S)ᵒᵖ ⥤ Type u) : Prop where
  /-- An adic Noetherian ring and its canonical quotient-power diagram present the space. -/
  exists_adicNoetherian :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A)
      (_ : TopologicalRing.IsAdicRing A) (_ : IsNoetherianRing A)
      (I : Ideal A) (_ : TopologicalRing.Ideal.IsIdealOfDefinition I)
      (structureHom : Spec (.of A) ⟶ S),
        IsDirectedAffineThickeningColimit (powerThickenings structureHom I) X

namespace IsAdicStarAffine

/-- An adic* presentation uses the actual compatible quotient-power diagram. -/
theorem spec {S : Scheme.{u}} (X : (Over S)ᵒᵖ ⥤ Type u) [IsAdicStarAffine X] :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A)
      (_ : TopologicalRing.IsAdicRing A) (I : Ideal A) (_ : I.FG)
      (_ : TopologicalRing.Ideal.IsIdealOfDefinition I)
      (structureHom : Spec (.of A) ⟶ S),
        IsDirectedAffineThickeningColimit (powerThickenings structureHom I) X :=
  ‹IsAdicStarAffine X›.exists_adicStar

/-- Characterization by an adic ring and its compatible quotient-power presentation. -/
theorem iff {S : Scheme.{u}} (X : (Over S)ᵒᵖ ⥤ Type u) :
    IsAdicStarAffine X ↔
      ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A)
        (_ : TopologicalRing.IsAdicRing A) (I : Ideal A) (_ : I.FG)
        (_ : TopologicalRing.Ideal.IsIdealOfDefinition I)
        (structureHom : Spec (.of A) ⟶ S),
          IsDirectedAffineThickeningColimit (powerThickenings structureHom I) X :=
  ⟨fun h ↦ h.exists_adicStar, fun h ↦ ⟨h⟩⟩

end IsAdicStarAffine

namespace IsNoetherianAffine

/-- A Noetherian affine formal space has an actual quotient-power presentation. -/
theorem spec {S : Scheme.{u}} (X : (Over S)ᵒᵖ ⥤ Type u) [IsNoetherianAffine X] :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A)
      (_ : TopologicalRing.IsAdicRing A) (_ : IsNoetherianRing A)
      (I : Ideal A) (_ : TopologicalRing.Ideal.IsIdealOfDefinition I)
      (structureHom : Spec (.of A) ⟶ S),
        IsDirectedAffineThickeningColimit (powerThickenings structureHom I) X :=
  ‹IsNoetherianAffine X›.exists_adicNoetherian

/-- Characterization by the compatible power diagram of an adic Noetherian ring. -/
theorem iff {S : Scheme.{u}} (X : (Over S)ᵒᵖ ⥤ Type u) :
    IsNoetherianAffine X ↔
      ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A)
        (_ : TopologicalRing.IsAdicRing A) (_ : IsNoetherianRing A)
        (I : Ideal A) (_ : TopologicalRing.Ideal.IsIdealOfDefinition I)
        (structureHom : Spec (.of A) ⟶ S),
          IsDirectedAffineThickeningColimit (powerThickenings structureHom I) X :=
  ⟨fun h ↦ h.exists_adicNoetherian, fun h ↦ ⟨h⟩⟩

end IsNoetherianAffine

end AlgebraicGeometry.FormalAlgebraicSpace
