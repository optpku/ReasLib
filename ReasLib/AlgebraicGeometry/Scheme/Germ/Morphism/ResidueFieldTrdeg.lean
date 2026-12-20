/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.SetTheory.Cardinal.ENat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Germ
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic

/-!
# Residue field transcendence degree for scheme germ representatives

A representative of a scheme germ morphism induces an extension from the residue field at the
target point to the residue field at the source point in the representative's neighborhood.
`Hom.Representative.residueFieldTrdeg` records the transcendence degree of this extension as an
extended natural number, sending every infinite cardinal value to `⊤`.
-/

@[expose] public section

open CategoryTheory
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Germ.Hom.Representative

/-- The transcendence degree of the residue-field extension induced by a representative of a
morphism of scheme germs, with all infinite cardinal values identified with `⊤ : ℕ∞`. -/
noncomputable def residueFieldTrdeg {X Y : Germ} (f : Representative X Y) : ℕ∞ :=
  Cardinal.toENat
    (Algebra.trdeg
      (Y.scheme.residueField (f.hom (X.pointIn f.neighborhood f.mem_neighborhood)))
      (f.neighborhood.toScheme.residueField
        (X.pointIn f.neighborhood f.mem_neighborhood)))

end AlgebraicGeometry.Scheme.Germ.Hom.Representative

namespace AlgebraicGeometry.Scheme.Germ.Hom

end AlgebraicGeometry.Scheme.Germ.Hom

namespace AlgebraicGeometry.Scheme.Germ.MorphismProperty

end AlgebraicGeometry.Scheme.Germ.MorphismProperty
