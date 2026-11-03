/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import ReasLib.Algebra.Category.CommRing.Sheaf.Internal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.CommRingHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.CommRingSheafification

/-!
# Pullback of quasi-coherent algebras on algebraic spaces

A morphism of algebraic spaces induces inverse image of commutative-ring sheaves on
small étale sites by transporting the left-exact type-valued inverse image through
internal commutative rings. Quasi-coherent algebras are pulled back by the sheaf
pushout of that inverse image along the inverse-image structure map `f⁻¹ 𝒪_X ⟶ 𝒪_Y`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.Sheaf
open CategoryTheory.Sheaf.InternalCommRing
open CategoryTheory.Sheaf.InternalRing
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

end AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder
