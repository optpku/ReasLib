/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SectionsWithSupport
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.Modules

universe u

variable {S : Scheme.{u}} {X U : AlgebraicSpace S}

/- Lemma 70.14.5: on every étale chart, the supported subsheaf consists exactly of sections
whose support lies over the closed complement of the open subspace. -/

/- Lemma 70.14.5 (1): every affine étale chart admits a finitely generated ideal cutting out
the inverse image of the closed complement of a quasi-compact open subspace. -/

/- Lemma 70.14.5 (2): on an affine étale chart, the supported sections are precisely those
annihilated by a power of any finitely generated ideal cutting out the inverse image. -/

/- Lemma 70.14.5 (3): sections of a quasi-coherent module supported in the complement of a
quasi-compact open subspace form a quasi-coherent sheaf. -/

