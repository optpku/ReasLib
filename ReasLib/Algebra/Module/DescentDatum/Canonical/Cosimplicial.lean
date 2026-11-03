/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Amitsur.CosimplicialModule.Coefficients
public import ReasLib.Algebra.Module.DescentDatum.Canonical
public import ReasLib.Algebra.Module.DescentDatum.Cosimplicial

/-!
# The cosimplicial module of canonical descent data

The cosimplicial module associated to canonical scalar-extension descent data
is naturally isomorphic to the Amitsur cosimplicial module with coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory ModuleCat Opposite
open scoped ChangeOfRings TensorProduct TensorProduct.Right

universe u

namespace Module.DescentDatum

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

end Module.DescentDatum
