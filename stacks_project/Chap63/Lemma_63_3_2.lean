/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero.ProperSupport
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale

universe u

/- Lemma 63.3.2: for a separated étale morphism `j : U ⟶ X` and an abelian
sheaf `F` on `U_étale`, the image of the injective comparison `j_! F ⟶ j_* F`
is the subsheaf of sections with support proper over the étale base object. -/

