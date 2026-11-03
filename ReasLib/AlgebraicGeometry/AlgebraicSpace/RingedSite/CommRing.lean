/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Basic

/-!
# Commutative structure sheaf on the small étale site of an algebraic space

The structure sheaf `𝒪_X` is the global-sections functor `U ↦ Γ(U, 𝒪_U)`, retained as a
sheaf of commutative rings so that tensor products and internal Hom of `𝒪_X`-modules are the
canonical ringed-site operations.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
