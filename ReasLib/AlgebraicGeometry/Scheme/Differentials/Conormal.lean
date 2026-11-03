/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# The conormal sequence for an immersion of schemes

For an immersion `i : Z ⟶ X` over a scheme `S`, the canonical conormal map and the
pullback comparison on relative differentials form a right-exact sequence

  `C_{Z/X} ⟶ i^* Ω_{X/S} ⟶ Ω_{Z/S} ⟶ 0`.

The two arrows and their short complex are explicit data. Exactness and epimorphy are recorded
separately.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Conormal.Differentials

variable {Z X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.Conormal.Differentials
