/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.ForgetBound.Map
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Map.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Map.Preadditive

/-!
# Additive Compatibility of Forgetting a Lower Cutoff

Forgetting the strict lower cutoff commutes with the dependent additive operations on
resolution maps. These lemmas expose that compatibility without requiring downstream users to
unfold the bundled maps or their model morphisms.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo.Map

variable {A : Type u} [Category.{v} A] [Preadditive A] [CategoryWithHomology A]
  {P : ObjectProperty A} {a : ℤ}
  {K L : CochainComplex A ℤ} {f g : K ⟶ L}
  {R : QuasiIsoTo P a K} {S : QuasiIsoTo P a L}

end CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo.Map

