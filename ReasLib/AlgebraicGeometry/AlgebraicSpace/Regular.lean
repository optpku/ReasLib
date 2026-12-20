/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.SerreCondition

/-!
# Regular algebraic spaces

An algebraic space is regular when it admits a representable étale locally-surjective atlas
from a regular scheme, in the sense of the étale-local type-property of schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space is regular if it admits a representable étale locally-surjective atlas
whose source is a regular scheme. -/
@[mk_iff]
class IsRegular {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- There is a representable étale locally-surjective atlas from a regular scheme. -/
  exists_regular_etaleCover :
    existsSurjectiveEtale (Scheme.Regular : ObjectProperty Scheme.{u}) X

namespace IsRegular

end IsRegular

end AlgebraicGeometry.AlgebraicSpace
