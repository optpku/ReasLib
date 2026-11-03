/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Covering
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Definition 78.9.3 (1): A pseudo `G`-torsor is a principal homogeneous
`G`-space over `B` when it acquires sections on an fpqc covering of `B`. -/
@[stacks 04TY] #check
  (AlgebraicGeometry.GroupAlgebraicSpace.isTorsor_iff :
    ∀ {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)
      (X : GroupAlgebraicSpace.Action G),
      AlgebraicGeometry.GroupAlgebraicSpace.IsTorsor G X ↔
        Mod.IsPseudoTorsor X ∧
          ∃ U : B.Cover (AlgebraicSpace.fpqcPrecoverage S),
            ∀ i : U.I₀, Nonempty ((Over.mk (U.f i) : Over B) ⟶ X.X))

/- Definition 78.9.3 (2): For `τ` among Zariski, étale, smooth, syntomic, and
fppf, a pseudo `G`-torsor is a `τ` `G`-torsor when it acquires sections on a
`τ`-covering. -/

/- Definition 78.9.3 (3): A principal homogeneous `G`-space is quasi-isotrivial
when it is a torsor for the étale topology. -/

/- Definition 78.9.3 (4): A principal homogeneous `G`-space is locally trivial
when it is a torsor for the Zariski topology. -/

