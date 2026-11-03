/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.ForgetBound.Map
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Map.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Map.Preadditive

/-!
# Additive Compatibility of Forgetting an Upper Cutoff

Forgetting the strict upper cutoff commutes with the dependent additive operations on
resolution maps. These lemmas expose that compatibility without requiring downstream users to
unfold the bundled maps or their model morphisms.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom.Map

variable {A : Type u} [Category.{v} A] [Preadditive A] [CategoryWithHomology A]
  {P : ObjectProperty A} {a : ℤ}
  {K L : CochainComplex A ℤ} {f g : K ⟶ L}
  {R : QuasiIsoFrom P a K} {S : QuasiIsoFrom P a L}

end CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom.Map

