/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Category
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FourierMukai
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn

open AlgebraicGeometry CategoryTheory

universe u

/- Definition 57.8.1: The Fourier--Mukai functor with kernel `K` is the composite of
derived pullback to `X ×ₛ Y`, derived tensor product with `K`, and derived pushforward to `Y`.
Its restrictions to preserved subcategories are also called Fourier--Mukai functors. -/

section

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
  (K : RingedSpace.ModuleDerived (Limits.pullback f g).toRingedSpace)

/- The unrestricted restriction API applies to quasicoherent complexes. -/

/- The unrestricted restriction API applies to perfect complexes. -/

variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

/- The unrestricted restriction API applies to coherent complexes. -/

/- The unrestricted restriction API applies to bounded coherent complexes. -/

/- The unrestricted restriction API applies to bounded-below coherent complexes. -/

/- The unrestricted restriction API applies to bounded-above coherent complexes. -/

end
