/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Syntomic.Basic
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import ReasLib.CategoryTheory.Sites.Family.Covering

/-!
# Syntomic covering families of schemes

This leaf provides both indexed syntomic covering families over a fixed scheme
and the `Scheme.Cover` presentation used by site constructions.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SemiRepresentableFamily.Over

universe u v

namespace AlgebraicGeometry.Scheme

variable {T : Scheme.{u}} {ι : Type v}

/-- The map on points induced by an indexed family of schemes over `T`. -/
abbrev syntomicCoveringPointMap (family : ι → Over T) : (Σ i, (family i).left) → T :=
  fun p ↦ (family p.1).hom.base p.2

/-- An indexed family over `T` is syntomically covering when its arrows form a
covering family for the canonical syntomic precoverage. -/
abbrev SyntomicCovering (family : ι → Over T) : Prop :=
  IsCovering (Scheme.precoverage @Syntomic)
    (ofArrows (fun i ↦ (family i).left) fun i ↦ (family i).hom)

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

variable (T : Scheme.{u})

namespace SyntomicCover

end SyntomicCover

end AlgebraicGeometry
