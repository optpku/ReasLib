/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale

universe u

/- Lemma 59.39.4: if `f : X ⟶ S` is submersive and the geometric fibres of `f` are
connected, then for every sheaf `F` on `S_étale` one has
`Γ(S, F) = Γ(X, f_small⁻¹ F)`, as bijectivity of `restrictGlobalSection`. -/

