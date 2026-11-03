/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Branch
public import ReasLib.AlgebraicGeometry.Scheme.Unibranch
public import ReasLib.RingTheory.LocalRing.Branches.Unibranch
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (x : X)
variable (Ah : Type v) [CommRing Ah] [Algebra (X.presheaf.stalk x) Ah]
  [IsHenselizationOf (X.presheaf.stalk x) Ah]
variable (Ash : Type v) [CommRing Ash] [Algebra (X.presheaf.stalk x) Ash]
  [IsStrictHenselizationOf (X.presheaf.stalk x) Ash]

/- Lemma 28.15.6 (1): the branch number of a scheme `X` at a point `x`, computed from a chosen
henselization of `X.presheaf.stalk x`, is `1` if and only if `X` is unibranch at `x`. -/

/- Lemma 28.15.6 (2): the geometric branch number of a scheme `X` at a point `x`, computed from
a chosen strict henselization of `X.presheaf.stalk x`, is `1` if and only if `X` is geometrically
unibranch at `x`. -/

end AlgebraicGeometry.Scheme
