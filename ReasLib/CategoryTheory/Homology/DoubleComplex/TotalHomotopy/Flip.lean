/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalHomotopy
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalSymmetry

/-!
# Totalization of homotopies in the second direction

Second-direction homotopies are first-direction homotopies after flipping a double complex.
This file transports the generic total-homotopy API across the canonical symmetry of total
complexes.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex HomotopyCategory

noncomputable section

universe v u

namespace HomologicalComplex₂

namespace Total.Homotopy.Second

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K L : HomologicalComplex₂ C (up ℤ) (up ℤ)}
variable [K.HasTotal (up ℤ)] [L.HasTotal (up ℤ)]

/-- The degree-`q` comparison between flipping a second-direction shift and shifting the flipped
double complex. -/
noncomputable def flipSecondShiftComponent
    (M : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n q : ℤ) :
    ((flipFunctor C (up ℤ) (up ℤ)).obj ((shiftFunctor₂ C n).obj M)).X q ≅
      (M.flip⟦n⟧).X q :=
  Iso.refl _

namespace FromFlipToShift

/-- Transport a raw component family on flipped shifted double complexes to the corresponding
second-direction bidegree-shift components before flipping. -/
@[stacks 0G6A "unflip shifted bidegree components"]
noncomputable def componentOf (n : ℤ)
    (f : ∀ q p : ℤ, (K.flip.X q).X p ⟶ (L.flip⟦n⟧.X q).X p) (p q : ℤ) :
    (K.X p).X q ⟶ ((L.bidegreeShift 0 n).X p).X q :=
  f q p ≫
    (CochainComplex.shiftFunctorObjXIso L.flip n q (q + n) rfl).hom.f p ≫
      (L.shiftFunctor₂XXIso p q n (q + n) rfl).inv ≫
        (((shiftFunctor₂ C n).obj L).shiftFunctor₁XXIso p 0 p
          (Int.add_zero p).symm q).inv

/-- The bidegree `(p,q)` component of the map obtained by unflipping a shifted target. -/
noncomputable def component (n : ℤ)
    (f : K.flip ⟶ L.flip⟦n⟧) (p q : ℤ) :
    (K.X p).X q ⟶ ((L.bidegreeShift 0 n).X p).X q :=
  componentOf n (fun q p ↦ (f.f q).f p) p q

end FromFlipToShift

end Total.Homotopy.Second

end HomologicalComplex₂
