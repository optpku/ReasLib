/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Affine
public import ReasLib.RingTheory.PicardGroup.Invertible
import StacksCheckRecall

@[expose] public section

universe u

section

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R)

/- Definition 111.40.4 (1): an `R`-module `M` is invertible if `tilde M` is an invertible sheaf
on `Spec R`. -/

end

section

variable {R : Type u} [CommRing R] (M : ModuleCat R)

/- Definition 111.40.4 (2): an `R`-module `M` is trivial if it is isomorphic to `R` as an
`R`-module. -/

end
