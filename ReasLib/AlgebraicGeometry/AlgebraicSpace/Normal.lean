/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.Scheme.Normal

/-!
# Normal algebraic spaces

An algebraic space is normal when it admits a representable étale locally-surjective atlas
from a normal scheme, in the sense of the étale-local type-property of schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space is normal if it admits a representable étale locally-surjective atlas
whose source is a normal scheme. -/
@[mk_iff]
class IsNormal {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- There is a representable étale locally-surjective atlas from a normal scheme. -/
  exists_normal_etaleCover :
    existsSurjectiveEtale (Scheme.isNormal : ObjectProperty Scheme.{u}) X

namespace IsNormal

end IsNormal

end AlgebraicGeometry.AlgebraicSpace
