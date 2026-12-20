/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.Grp.Abelian
public import ReasLib.CategoryTheory.Homology.DoubleComplex.BidegreeShift

/-!
# Signs and period transport for double complexes

For unsigned maps between shifted triangles, the signs on the third arrows multiply to
`(-1)^(p + q)` at bidegree `(p, q)`. This is the sign used for the TR3 filler.

For a double complex of abelian groups with a `(3, -3)` period isomorphism,
`Matress.periodComponent` removes the bidegree sign from the induced map on components,
producing an isomorphism from the component at `(p, q)` to the one at `(p + 3, q - 3)`.
`Matress.dualPeriod` negates both maps of the period isomorphism for use after
opposite-index duality.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex₂

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Matress

/-- TR3 sign for unsigned shifted triangle maps: normalized source and target
third arrows contribute (-1)^(-p) and (-1)^q, respectively. -/
def fillerSign (p q : ℤ) : ℤˣ := (p + q).negOnePow

/-- The two normalized triangle signs give precisely the filler sign. -/
theorem fillerSign_from_triangle_signs (p q : ℤ) :
    (-p).negOnePow * q.negOnePow = fillerSign p q := by
  rw [Int.negOnePow_neg, ← Int.negOnePow_add]
  rfl

/-- At bidegree `(0, 0)`, the filler sign is trivial. -/
theorem fillerSign_zero : fillerSign 0 0 = 1 := rfl

/-- The inverse-rotation counterexample occurs at an odd bidegree sum. -/
theorem fillerSign_zero_one : fillerSign 0 1 = -1 := rfl

/-- Negate the actual period isomorphism; its forward and inverse maps both
change sign. This is the period required after opposite-index duality. -/
def dualPeriod {K : HomologicalComplex₂ AddCommGrpCat (up ℤ) (up ℤ)}
    (period : K ≅ K.bidegreeShift 3 (-3)) : K ≅ K.bidegreeShift 3 (-3) :=
  (-1 : ℤˣ) • period

/-- The unsigned component transport of a signed `(3,-3)` double-complex period. -/
def periodComponent {K : HomologicalComplex₂ AddCommGrpCat (up ℤ) (up ℤ)}
    (period : K ≅ K.bidegreeShift 3 (-3)) (p q p' q' : ℤ)
    (hp : p' = p + 3) (hq : q' = q - 3) : (K.X p).X q ≅ (K.X p').X q' :=
  (p + q).negOnePow •
    ((HomologicalComplex.eval _ _ p ⋙ HomologicalComplex.eval _ _ q).mapIso period ≪≫
    ((HomologicalComplex₂.shiftFunctor₂ AddCommGrpCat (-3)).obj K).shiftFunctor₁XXIso
      p 3 (p + 3) rfl q ≪≫
    K.shiftFunctor₂XXIso (p + 3) q (-3) (q - 3) rfl ≪≫
    eqToIso (congrArg (fun r => (K.X r).X (q - 3)) hp.symm) ≪≫
    eqToIso (congrArg (fun r => (K.X p').X r) hq.symm))

end Matress

namespace Matress

end Matress

end HomologicalComplex₂

end
