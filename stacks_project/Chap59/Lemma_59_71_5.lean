/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Pullback
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u v w

namespace CategoryTheory.Sheaf

variable {X Y : Scheme.{u}}

/- Lemma 59.71.5 (1): if `F` is a constructible sheaf of sets on `Yₑₜ`, then the inverse image
along `f : X ⟶ Y` is a constructible sheaf of sets on `Xₑₜ`. -/

/- Lemma 59.71.5 (2): if `F` is a constructible sheaf of abelian groups on `Yₑₜ`, then the
inverse image along `f : X ⟶ Y` is a constructible sheaf of abelian groups on `Xₑₜ`. -/

/- Lemma 59.71.5 (3): if `Λ` is Noetherian and `F` is a constructible sheaf of `Λ`-modules on
`Yₑₜ`, then the inverse image is a constructible sheaf of `Λ`-modules on `Xₑₜ`. -/

end CategoryTheory.Sheaf
