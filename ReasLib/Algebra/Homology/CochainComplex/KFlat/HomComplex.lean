/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Module
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flatness of Hom complexes

This leaf owns the K-flatness result for the module-valued Hom complex whose source is a
projective-minus representative of a perfect derived object.

@stack 0BYQ
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CochainComplex.ProjectiveMinus

variable {R : Type u} [CommRing R]

/- Proof strategy: choose a bounded finite-projective representative from `hP`, use projectivity
of `P` to upgrade the derived isomorphism to a homotopy equivalence, transport Hom complexes along
that equivalence, identify the finite-projective Hom complex with the tensor product of the dual
complex and `K`, and apply K-flat stability under tensor products and homotopy equivalence. -/

end CochainComplex.ProjectiveMinus
