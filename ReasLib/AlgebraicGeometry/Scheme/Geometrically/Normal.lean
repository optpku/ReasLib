/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Sections
public import ReasLib.RingTheory.Normal.GeometricallyNormal

/-!
# Geometrically normal schemes over a field

This leaf owns pointwise and global geometric normality for schemes over a
field, together with equivalent stalk-algebra criteria.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable (X : Over (Spec (CommRingCat.of k)))

/-- A scheme over a field is geometrically normal at a point when every local
ring above that point after every field extension is normal. -/
@[stacks 038M]
abbrev geometricallyNormalAt (x : X.left) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K],
    ∀ x' : FieldExtension.baseChange k K X.hom,
      FieldExtension.toSource k K X.hom x' = x →
        IsNormalRing ((FieldExtension.baseChange k K X.hom).presheaf.stalk x')

/-- A scheme over a field is geometrically normal when it is geometrically normal at every point. -/
@[stacks 038M]
abbrev geometricallyNormal : Prop :=
  ∀ x : X.left, geometricallyNormalAt X x

/-- The affine-open section rings of a scheme over a field are geometrically normal when each is
geometrically normal over the base field through its canonical section-ring algebra. -/
@[stacks 038O]
def affineOpenSectionsGeometricallyNormal : Prop :=
  ∀ U : X.left.affineOpens,
    Algebra.IsGeometricallyNormal k (sectionsAlg X (U : X.left.Opens))

end AlgebraicGeometry.SchemeOverField
