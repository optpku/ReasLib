/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Basic.Finite.Defs
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Basic

/-!
# Affine étale covering families

An affine étale covering family has affine formal algebraic chart sources,
étale chart maps, and a locally surjective coproduct map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.ChosenBigFppfSite

universe u v

namespace AlgebraicGeometry.ChosenBigFppfSite

namespace IsEtaleAffineCover

end IsEtaleAffineCover

end AlgebraicGeometry.ChosenBigFppfSite

namespace AlgebraicGeometry.IsFormalAlgebraicSpace

namespace HasFiniteAffineEtaleAtlas

end HasFiniteAffineEtaleAtlas

namespace HasAffineEtaleCover

end HasAffineEtaleCover

end AlgebraicGeometry.IsFormalAlgebraicSpace
