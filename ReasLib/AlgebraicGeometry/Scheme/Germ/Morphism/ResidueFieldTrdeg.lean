/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.SetTheory.Cardinal.ENat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.EtaleLocal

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
