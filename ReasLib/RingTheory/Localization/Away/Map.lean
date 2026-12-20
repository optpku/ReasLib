/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of principal localizations

Mathlib defines the canonical ring map `Localization.awayMap`.  This leaf
records its composition law at the principal-localization interface, without
exposing the submonoid-containment witnesses used by `IsLocalization.map`.
-/

@[expose] public section

universe u v w

namespace Localization.Away

variable {R : Type u} {S : Type v} {T : Type w}
variable [CommSemiring R] [CommSemiring S] [CommSemiring T]

/-- The algebra-hom owner of the canonical map from the localization away from `a` to the
localization away from `f * a`. -/
@[stacks 0BBI "multiplication map between principal localizations"]
noncomputable def mapMulₐ (a f : R) :
    Localization.Away a →ₐ[R] Localization.Away (f * a) :=
  IsLocalization.Away.liftAlgHom
    (S := Localization.Away a) (P := Localization.Away (f * a)) (A := R)
    (f := Algebra.ofId R (Localization.Away (f * a))) a
    (by
      change IsUnit (algebraMap R (Localization.Away (f * a)) a)
      exact IsLocalization.Away.isUnit_of_dvd
        (S := Localization.Away (f * a)) (x := f * a) (dvd_mul_left a f))

/-- The RingHom view of `mapMulₐ`; the algebra-hom definition remains the canonical owner. -/
@[stacks 0BBI "multiplication map ring-hom view"]
noncomputable abbrev mapMul (a f : R) :
    Localization.Away a →+* Localization.Away (f * a) :=
  (mapMulₐ a f).toRingHom

end Localization.Away
