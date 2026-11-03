/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.Locus.FiniteTypeCounterexample
import StacksCheckRecall

open CategoryTheory
open scoped FittingIdeal

#check (AlgebraicGeometry.BinarySequenceSpectrum.CoordinateRing : Type)

#check (AlgebraicGeometry.Scheme.FittingIdealFiniteTypeCounterexample.finiteSupportIdeal :
  Ideal AlgebraicGeometry.BinarySequenceSpectrum.CoordinateRing)

#check (AlgebraicGeometry.Scheme.FittingIdealFiniteTypeCounterexample.sheaf :
  ∀ _ : Ideal AlgebraicGeometry.BinarySequenceSpectrum.CoordinateRing,
    AlgebraicGeometry.BinarySequenceSpectrum.spectrum.Modules)

#check (Module.Finite.quotient
  AlgebraicGeometry.BinarySequenceSpectrum.CoordinateRing :
  ∀ m : Ideal AlgebraicGeometry.BinarySequenceSpectrum.CoordinateRing,
    Module.Finite AlgebraicGeometry.BinarySequenceSpectrum.CoordinateRing
      (AlgebraicGeometry.BinarySequenceSpectrum.CoordinateRing ⧸ m))

/- Example 31.9.8: the identity of the binary-sequence spectrum does not factor through the
Fitting flat locus of the associated finite-type flat quotient sheaf. -/

