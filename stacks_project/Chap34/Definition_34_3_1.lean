/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Zariski
import StacksCheckRecall

@[expose] public section

universe u v

/- Definition 34.3.1: a Zariski covering of a scheme is a family of open immersions whose
ranges cover the target scheme. -/

/- The canonical bundled representation of a Zariski cover of a scheme. -/
#check AlgebraicGeometry.Scheme.OpenCover

/- The ranges of the members of a bundled scheme open cover form a topological open cover. -/
#check AlgebraicGeometry.Scheme.OpenCover.isOpenCover_opensRange
