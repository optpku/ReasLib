/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.Over

/-!
# Relative spectra as affine objects over an algebraic space

The relative spectrum of a quasi-coherent algebra has an affine structural
projection and defines an object of the category of affine morphisms over its base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace AffineMorphismOver

end AffineMorphismOver

end AlgebraicGeometry.AlgebraicSpace
