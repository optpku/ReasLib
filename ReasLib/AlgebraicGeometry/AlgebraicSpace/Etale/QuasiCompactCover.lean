/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact

/-!
# Quasi-compact étale scheme coverings of algebraic spaces

A Zariski covering by quasi-compact surjective étale scheme charts exists if and
only if there is an étale family of schemes with quasi-compact self-fibre
projections whose coproduct is surjective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace existsZariskiCoverQuasiCompactSurjectiveEtale

end existsZariskiCoverQuasiCompactSurjectiveEtale

namespace existsEtaleCoverQuasiCompactSelfFibre

end existsEtaleCoverQuasiCompactSelfFibre

end AlgebraicGeometry.AlgebraicSpace
