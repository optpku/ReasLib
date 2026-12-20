/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.TwistGluing

/-!
# Finite type relative projective spectra

This module records the affine-model finite type condition for a graded algebra sheaf and
its consequences for a relative projective spectrum and its integral twists.
-/

@[expose] public section

open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AffineOpenSectionProj

end AlgebraicGeometry.AffineOpenSectionProj

namespace SheafOfModules.RingedSite.GradedAlgebraSheaf

end SheafOfModules.RingedSite.GradedAlgebraSheaf

namespace AlgebraicGeometry.Scheme.RelativeProjTwist.Presentation

variable {S X : Scheme.{u}} {p : X ⟶ S}
variable {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf} [𝒜.IsCommutative]
variable {A σ : S.affineOpens → Type u}
variable [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
variable [∀ U, AddSubgroupClass (σ U) (A U)]
variable {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
variable [∀ U, GradedRing (sectionGrading U)]
variable {P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U)}

end AlgebraicGeometry.Scheme.RelativeProjTwist.Presentation

namespace AlgebraicGeometry.Scheme.Hom

variable {S X : Scheme.{u}} {p : X ⟶ S}

namespace AbsoluteProjModel

end AbsoluteProjModel

namespace RelativeProjPresentation

/-- A relative projective-spectrum presentation has finite degree-zero algebras when every
canonical base-to-degree-zero map is finite. -/
def FiniteDegreeZeroAlgebra (P : RelativeProjPresentation p) : Prop :=
  ∀ s : S, (P.affineChart s).affineAlgebra.baseToZero.hom.Finite

/-- A relative projective-spectrum presentation is affine-locally of finite type over the base
when every canonical base-to-total-ring map is of finite type. -/
def FiniteTypeAsBaseAlgebra (P : RelativeProjPresentation p) : Prop :=
  ∀ s : S, (P.affineChart s).affineAlgebra.baseToRing.hom.FiniteType

end RelativeProjPresentation

end AlgebraicGeometry.Scheme.Hom
