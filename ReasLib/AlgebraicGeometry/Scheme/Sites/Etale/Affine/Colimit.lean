/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Affine.Small
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Affine.Pullback
public import ReasLib.CategoryTheory.Sites.Cofiltered.ColimitTopology

/-!
# Affine etale sites in directed inverse systems

This file constructs the affine etale base-change functors and the resulting
explicit cofiltered site diagram for an inverse system with affine transition
morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.AffineEtaleColimit

variable {S T : Scheme.{u}}

variable {I : Type u} [Preorder I]
variable (D : OrderDual I ⥤ Scheme.{u})
variable [hD : ∀ {i j : I} (hij : i ≤ j), IsAffineHom (D.map (homOfLE hij))]

end AlgebraicGeometry.Scheme.AffineEtaleColimit
