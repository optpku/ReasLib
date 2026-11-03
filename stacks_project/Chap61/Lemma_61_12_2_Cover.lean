/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import ReasLib.CategoryTheory.Sites.Family.Covering
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc

/-!
# Pro-étale covering families of schemes

This module relates indexed families in a slice category and fixed-target
scheme covers to the canonical pro-étale precoverage.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SemiRepresentableFamily.Over

universe u v

namespace AlgebraicGeometry.Scheme

variable {T : Scheme.{u}} {ι : Type v}

/-- An indexed family over `T` is a pro-étale covering when its arrows form a
cover for the canonical pro-étale precoverage. -/
abbrev ProetaleCovering (family : ι → Over T) : Prop :=
  IsCovering Scheme.proetalePrecoverage
    (ofArrows (fun i ↦ (family i).left) fun i ↦ (family i).hom)

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

variable {T : Scheme.{u}} {ι : Type v}

/-- A fixed-target pro-étale cover in the canonical pro-étale precoverage. -/
abbrev ProetaleCover (T : Scheme.{u}) :=
  T.Cover Scheme.proetalePrecoverage

namespace ProetaleCover

end ProetaleCover

end AlgebraicGeometry
