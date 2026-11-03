/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap66.Definition_66_4_1_Points
import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RelativeObjectProperty

/-!
# Fibres of relative conditions

A morphism of algebraic spaces has a relative object-level condition such as (β),
decent, reasonable, or very reasonable when, loosely speaking, its fibres have that
property. The precise test is scheme-base-change of the source; field-valued fibres
are the informal special case.
-/

/- Field-valued fibres arise by specializing the scheme test object to
`Over.mk y.structureHom` and the map to `y.hom`. The informal description is not a
converse criterion based only on field-valued fibres. Decency is useful for
specializations of points on `|X|`; reasonableness is stronger and technically easy
to work with. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Remark 68.17.10 -/

end AlgebraicGeometry.AlgebraicSpace
