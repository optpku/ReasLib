/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.DiagonalRepresentable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.PairQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Descent.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineOnAffineSchemes

/-!
# The relative spectrum of an algebraic-space algebra

The original functor of base arrows and descended algebra maps has the actual
scheme atlas obtained by gluing section spectra. Its diagonal has the concrete
coincidence schemes constructed from relative equalizers. These supplied data
make it an algebraic space, with the projection that forgets the algebra map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace
