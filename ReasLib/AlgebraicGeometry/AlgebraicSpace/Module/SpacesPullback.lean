/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SpacesGrothendieck
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SpacesHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension

/-!
# Module pullback on the spaces-étale site

This module re-exports the spaces-étale ringed-site morphisms induced by morphisms
of algebraic spaces and the commutative coefficient presheaves used for tensor
extension of scalars. It also exposes the imported derived module theory and
the general theory of Grothendieck abelian categories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace
