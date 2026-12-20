/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalGeneration
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Ideal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact

/-!
# Lifting morphisms through isomorphisms over an open subspace

A factorization through an open subspace and an isomorphism over that subspace
determine a lift, including a canonical lift into a fibre product.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The canonical lift of a morphism factoring through `U` along a morphism that is
an isomorphism over `U`. -/
noncomputable def liftAdmissible {S : Scheme.{u}} {W X X' : AlgebraicSpace S}
    (U : OpenSubspace X) (b : X' ⟶ X)
    (hU : W ⟶ U.X) (hiso : IsIso (pullback.fst U.ι b)) : W ⟶ X' :=
  hU ≫ (@inv (AlgebraicSpace S) _ _ _ (pullback.fst U.ι b) hiso) ≫ pullback.snd U.ι b

end AlgebraicGeometry.AlgebraicSpace
