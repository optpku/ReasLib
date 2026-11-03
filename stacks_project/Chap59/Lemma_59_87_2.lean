/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.GeometricallyReduced
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.Scheme

/-Lemma 59.87.2: for a cartesian square of schemes with `f` flat and locally of finite
presentation with geometrically reduced fibres, and for every sheaf of sets `F` on `T_étale`,
the comparison `f⁻¹ g_* F ⟶ h_* e⁻¹ F` is an isomorphism. -/

/- Each component of the étale sheaf base-change comparison is an isomorphism. -/

end AlgebraicGeometry.Scheme
