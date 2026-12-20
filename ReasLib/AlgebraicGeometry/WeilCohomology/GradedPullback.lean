/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil

/-!
# Pullback on a homogeneous part of pre-Weil cohomology

Pullback along `f : X ⟶ Y` preserves each homogeneous part of a pre-Weil
theory. The map `pullbackGrade` restricts the domain and codomain of the
cohomology pullback to the part indexed by `p`, giving an `F`-linear map
from the homogeneous cohomology of `Y` to that of `X`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u v w x y z

namespace WeilCohomology.PreWeilTheory

/-- Pullback on a pre-Weil theory restricted to one homogeneous bidegree. -/
noncomputable def pullbackGrade
    {F : Type u} [Field F] [CharZero F]
    {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type v} [Category.{v} V] {H Picard Cycle : V → Type w}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    [∀ X, AddCommGroup (Picard X)] [∀ X, Ring (Cycle X)]
    (T : PreWeilTheory F TateLine V H Picard Cycle) {X Y : V}
    (f : X ⟶ Y) (p : ℤ) : T.Hgrade Y p →ₗ[F] T.Hgrade X p :=
  LinearMap.codRestrict (T.Hgrade X p)
    ((T.pullback f).toLinearMap.domRestrict (T.Hgrade Y p)) (T.pullback_mem f p)

end WeilCohomology.PreWeilTheory

namespace WeilCohomology.SchemePreWeilTheory

end WeilCohomology.SchemePreWeilTheory
