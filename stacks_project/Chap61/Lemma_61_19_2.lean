/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleFullyFaithful
import StacksCheckRecall

/-!
# Lemma 61.19.2

The adjunction unit of `ε⁻¹ ⊣ ε_*` along `etaleToProEt` is an isomorphism on
every sheaf of sets on `X.Etale`.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})
variable [∀ P : X.Etaleᵒᵖ ⥤ Type (u + 1), (etaleToProEt X).op.HasLeftKanExtension P]
variable [HasWeakSheafify (ProEt.topology X) (Type (u + 1))]

/- Lemma 61.19.2: for a scheme `X` and every sheaf of sets `F` on `X.Etale`,
the adjunction map `F ⟶ ε_* ε⁻¹ F` is an isomorphism, i.e.,
`ε⁻¹ F` evaluated at `u(U)` agrees with `F(U)` for `U` in `X.Etale`. -/

end AlgebraicGeometry.Scheme
