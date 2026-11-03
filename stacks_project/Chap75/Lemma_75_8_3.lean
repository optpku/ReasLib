/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.InternalHom.Coherent
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalClosed
open DerivedCategory.TStructure

universe u

/- Lemma 75.8.3: if `X` is a locally Noetherian algebraic space over a scheme `S`, `K` lies in
D⁻_Coh(𝒪_X), and `L` lies in D⁺_Coh(𝒪_X), then the derived sheaf Hom RHom(K, L) lies in
D⁺_Coh(𝒪_X). -/

