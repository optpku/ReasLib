/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Realization
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.RingTheory.GradedAlgebra.GeneratedBy

/-!
# Projectivity of relative projective spectra

This module relates affine-local generation of a graded algebra in degree one to projectivity
of the structural morphism of its equipped relative projective spectrum.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeProjRealization

end AlgebraicGeometry.Scheme.RelativeProjRealization

namespace AlgebraicGeometry.Scheme.Hom

variable {S X : Scheme.{u}} {p : X ⟶ S}

namespace AbsoluteProjModel

end AbsoluteProjModel

namespace RelativeProjPresentation.FiniteDegreeZeroAlgebra

end RelativeProjPresentation.FiniteDegreeZeroAlgebra

end AlgebraicGeometry.Scheme.Hom
