/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Catenary
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open TopologicalSpace
open scoped AlgebraicGeometry

universe u v

variable (S : Scheme.{u})

/- Lemma 28.11.2: catenarity of a scheme is equivalent to catenarity on an open cover, on every
affine-open section ring, or on the section rings of one affine open cover. -/

/- Moreover, an immersion presents a locally closed subscheme, and its source is
catenary when its target is catenary. -/

