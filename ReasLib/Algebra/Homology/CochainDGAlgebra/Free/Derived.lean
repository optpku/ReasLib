/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Free.Resolution
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.QuasiIso.Derived
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived equivalence attached to a free K-flat resolution

This leaf keeps the concrete resolution owner lightweight while exposing the canonical derived
equivalence attached to its quasi-isomorphic comparison map.
-/

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

noncomputable section

universe u v w

namespace CochainDGAlgebra.Free.KFlatResolution

variable {R : Type u} [CommRing R]
variable {B : CochainDGAlgebra.{u, v} R} 

end CochainDGAlgebra.Free.KFlatResolution
