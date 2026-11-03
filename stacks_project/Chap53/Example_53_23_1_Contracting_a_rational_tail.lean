/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalTail

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.RingedSpace.Hom
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

open RationalTail

/- Example 53.23.1 (Contracting a rational tail) (1): a rational tail records the selected component,
its unique reduced attachment, bijective evaluation, and genus-zero condition. -/

/- Example 53.23.1 (Contracting a rational tail) (2): the canonical morphism over the base field
contracts the selected component onto the complementary closure. -/

/- Example 53.23.1 (Contracting a rational tail) (3): the attachment point is a node of `X`. -/

/- Example 53.23.1 (Contracting a rational tail) (4): the attachment residue field is finite
over the base field. -/

/- Example 53.23.1 (Contracting a rational tail) (5): the attachment residue field is separable
over the base field. -/

/- Example 53.23.1 (Contracting a rational tail) (6): the contraction restricts to the identity
on the complementary closure. -/

/- Example 53.23.1 (Contracting a rational tail) (7): the contraction restricts to the component
collapse on the rational tail. -/

/- Example 53.23.1 (Contracting a rational tail) (8): the canonical structure-sheaf
pushforward map of the contraction is an isomorphism. -/

/- Example 53.23.1 (Contracting a rational tail) (9): the first higher direct image of the
structure sheaf under the contraction vanishes. -/

/- Example 53.23.1 (Contracting a rational tail) (10): the complementary closure is proper over
the base field. -/

/- Example 53.23.1 (Contracting a rational tail) (11): the complementary closure is
one-dimensional. -/

/- Example 53.23.1 (Contracting a rational tail) (12): the complementary closure is
at-worst-nodal. -/

/- Example 53.23.1 (Contracting a rational tail) (13): the complementary closure has the same
global functions as the base field. -/

/- Example 53.23.1 (Contracting a rational tail) (14): contraction preserves the genus. -/

end AlgebraicGeometry.SchemeOverField
