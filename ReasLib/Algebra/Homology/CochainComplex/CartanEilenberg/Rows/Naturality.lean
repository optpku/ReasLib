/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Rows
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of row comparisons for Cartan--Eilenberg resolutions

The pointwise row comparisons in `CartanEilenberg.Rows` are components of the chosen
cycles, image, and homology resolutions.  This leaf gives the vertical maps and the
component/naturality API used when those comparisons are assembled into larger diagrams.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex₂

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K : CochainComplex.Plus A}

namespace Row

/-- The map on row cycles induced by a vertical differential of the Cartan--Eilenberg bicomplex. -/
@[stacks 015H "the vertical map on row cycles"]
abbrev cyclesMap (I : CartanEilenbergResolution K) (p q r : ℤ) :
    Row.cycles I q p ⟶ Row.cycles I r p :=
  HomologicalComplex.cyclesMap (I.bicomplex.flip.d q r) p

/-- The map on row differential images induced by a vertical differential. -/
@[stacks 015H "the vertical map on row images"]
abbrev imageMap (I : CartanEilenbergResolution K) (p q r : ℤ) :
    Row.image I q p ⟶ Row.image I r p :=
  HomologicalComplex.imageMap (I.bicomplex.flip.d q r) p (p + 1)

/-- The map on row homology induced by a vertical differential. -/
@[stacks 015H "the vertical map on row homology"]
abbrev homologyMap (I : CartanEilenbergResolution K) (p q r : ℤ) :
    Row.homology I q p ⟶ Row.homology I r p :=
  HomologicalComplex.homologyMap (I.bicomplex.flip.d q r) p

end Row

namespace Cycles

/-- The forward pointwise cycles comparison is the evaluated resolution comparison followed by
the inverse row comparison. -/
@[simp, stacks 015J "computation of the pointwise cycles comparison"]
theorem resolutionToRow_hom (I : CartanEilenbergResolution K) (p q : ℤ) :
    (Cycles.resolutionToRow I q p).hom =
      (Cycles.resolutionEvalIso I p q).hom ≫ (I.bicomplex.rowCyclesIso p q).inv := rfl

/-- The inverse pointwise cycles comparison is computed by the inverse row comparison followed by
the inverse evaluated resolution comparison. -/
@[simp]
theorem resolutionToRow_inv (I : CartanEilenbergResolution K) (p q : ℤ) :
    (Cycles.resolutionToRow I q p).inv =
      (I.bicomplex.rowCyclesIso p q).hom ≫ (Cycles.resolutionEvalIso I p q).inv := rfl

end Cycles

namespace Image

/-- The forward pointwise image comparison is the evaluated resolution comparison followed by
the inverse row comparison. -/
@[simp, stacks 015J "computation of the pointwise image comparison"]
theorem resolutionToRow_hom (I : CartanEilenbergResolution K) (p q : ℤ) :
    (Image.resolutionToRow I q p).hom =
      (Image.resolutionEvalIso I p q).hom ≫
        (I.bicomplex.rowImageIso p (p + 1) q).inv := rfl

/-- The inverse pointwise image comparison is computed by the inverse row comparison followed by
the inverse evaluated resolution comparison. -/
@[simp]
theorem resolutionToRow_inv (I : CartanEilenbergResolution K) (p q : ℤ) :
    (Image.resolutionToRow I q p).inv =
      (I.bicomplex.rowImageIso p (p + 1) q).hom ≫
        (Image.resolutionEvalIso I p q).inv := rfl

end Image

namespace Homology

/-- The forward pointwise homology comparison is the evaluated resolution comparison followed by
the inverse row comparison. -/
@[simp, stacks 015J "computation of the pointwise homology comparison"]
theorem resolutionToRow_hom (I : CartanEilenbergResolution K) (p q : ℤ) :
    (Homology.resolutionToRow I q p).hom =
      (Homology.resolutionEvalIso I p q).hom ≫
        (I.bicomplex.rowHomologyIso p q).inv := rfl

/-- The inverse pointwise homology comparison is computed by the inverse row comparison followed by
the inverse evaluated resolution comparison. -/
@[simp]
theorem resolutionToRow_inv (I : CartanEilenbergResolution K) (p q : ℤ) :
    (Homology.resolutionToRow I q p).inv =
      (I.bicomplex.rowHomologyIso p q).hom ≫
        (Homology.resolutionEvalIso I p q).inv := rfl

end Homology

end CochainComplex.CartanEilenbergResolution
