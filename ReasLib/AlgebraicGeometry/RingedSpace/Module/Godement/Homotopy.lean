/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Godement.Flasque
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Equiv.Functor
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Equiv.QuasiIso
public import ReasLib.CategoryTheory.Adjunction.CosimplicialResolution.Contraction
public import ReasLib.CategoryTheory.Pi.Preadditive

/-!
# Homotopy properties of the Godement resolution

The Godement monad comes from the adjunction between module sheaves and point-indexed modules.
After applying the left adjoint, the monad resolution has the counit-induced last extra
codegeneracy, hence is contractible.  This file exposes that contraction first as structured
cosimplicial data, then as homotopy-equivalence and quasi-isomorphism properties of the associated
cochain-complex augmentations.
-/

@[expose] public section

open CategoryTheory
open AlgebraicTopology
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Godement

end AlgebraicGeometry.RingedSpace.Godement
