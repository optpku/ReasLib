/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.IdealPower.Slice
public import ReasLib.Algebra.Module.IdealPower.Quotient.Hom

/-!
# Ideal-power slices over quotient rings

For an ideal `I` of a commutative ring `A`, the slice `I ^ q / I ^ (q + m)`
is a module over `A ⧸ I ^ m`. When `m ≤ e`, it can also be viewed as a
module over `A ⧸ I ^ e` by restriction of scalars. For diagonal slices,
the inclusion `I ^ n ≤ I ^ r` with `r ≤ n` induces a transition map
`I ^ n / I ^ (2 * n) ⟶ I ^ r / I ^ (2 * r)` over `A ⧸ I ^ n`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace Ideal.PowerSlice

variable {A : Type u} [CommRing A]

/-- The slice `I ^ q / I ^ (q + m)`, bundled over the quotient ring `A ⧸ I ^ m`. -/
abbrev stageOver (I : Ideal A) (q m : ℕ) : ModuleCat.{u} (A ⧸ I ^ m) :=
  Ideal.PowerQuotient.stageOver I
    (Ideal.PowerSubmodule.stageObj I (ModuleCat.of A A) q) m

/-- The slice `I ^ q / I ^ (q + m)`, regarded as a module over `A ⧸ I ^ e`
when `m ≤ e`. -/
abbrev stageOverAt (I : Ideal A) (q m e : ℕ) (h : m ≤ e) :
    ModuleCat.{u} (A ⧸ I ^ e) :=
  (ModuleCat.restrictScalars (Ideal.Quotient.factorPow I h)).obj (stageOver I q m)

/-- The canonical `A ⧸ I ^ n`-linear map
`I ^ n / I ^ (2 * n) ⟶ I ^ r / I ^ (2 * r)` for `r ≤ n`. -/
noncomputable def diagonalTransition (I : Ideal A) (n r : ℕ) (h : r ≤ n) :
    stageOver I n n ⟶ stageOverAt I r r n h :=
  Ideal.PowerQuotient.Hom.lift I
    (Ideal.PowerSubmodule.stageObj I (ModuleCat.of A A) n) (stageOverAt I r r n h)
    (ModuleCat.ofHom
      ((mk I A r r).comp
        (Submodule.inclusion (Ideal.PowerSubmodule.stage_antitone I h))))

end Ideal.PowerSlice
