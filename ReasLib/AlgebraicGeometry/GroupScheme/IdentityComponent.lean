/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Group.ResidueField
public import ReasLib.AlgebraicGeometry.GroupScheme.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
public import ReasLib.CategoryTheory.Monoidal.Grp.Factorization
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import ReasLib.AlgebraicGeometry.GroupScheme.Subgroup.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.ConnectedComponent

/-!
# The identity component of a group scheme

This file constructs the canonical closed subgroup scheme supported on the connected component
of the identity of a group scheme over a field.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]

namespace IdentityComponent

/-- The connected component of the identity point, as a point of `ConnectedComponents`. -/
def component (G : SchemeOverField k) [GrpObj G] : ConnectedComponents G.left :=
  (η[G].left (IsLocalRing.closedPoint k) : ConnectedComponents G.left)

/-- The canonical flat ideal-sheaf datum supported on the connected component of the
identity. -/
def ideal (G : SchemeOverField k) [GrpObj G] : G.left.IdealSheafData :=
  G.left.connectedComponentIdeal (component G)

/-- The identity-component closed subscheme, regarded as a scheme over the base field. -/
def source (G : SchemeOverField k) [GrpObj G] : SchemeOverField k :=
  Over.mk ((ideal G).subschemeι ≫ G.hom)

/-- The structural morphism of `source G` is the composite through `G`. -/
theorem source_hom (G : SchemeOverField k) [GrpObj G] :
    (source G).hom = (ideal G).subschemeι ≫ G.hom := rfl

/-- The closed-subscheme inclusion of the identity component in `G`. -/
def inclusion (G : SchemeOverField k) [GrpObj G] : source G ⟶ G :=
  Over.homMk (ideal G).subschemeι

/-- The underlying scheme morphism of the identity-component inclusion is the canonical
closed-subscheme immersion. -/
theorem inclusion_left (G : SchemeOverField k) [GrpObj G] :
    (inclusion G).left = (ideal G).subschemeι := rfl

/-- The identity-component inclusion is a closed immersion on underlying schemes. -/
instance instIsClosedImmersionInclusion (G : SchemeOverField k) [GrpObj G] :
    IsClosedImmersion (inclusion G).left := by
  change IsClosedImmersion (ideal G).subschemeι
  infer_instance

/-- The identity-component inclusion is a monomorphism in the over category. -/
instance instMonoInclusion (G : SchemeOverField k) [GrpObj G] : Mono (inclusion G) :=
  Over.mono_of_mono_left (inclusion G)

end IdentityComponent

end AlgebraicGeometry.GroupScheme
