/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Filtration.Category
public import ReasLib.CategoryTheory.Subobject.Quotient.Intersection

/-!
# Page Representatives of a Filtered Morphism

The cycle and boundary expressions used by a filtered-complex spectral sequence depend only on
one morphism between filtered objects.  This file owns those morphism-level constructions; a
filtered complex obtains its page representatives by applying them to consecutive differentials.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory
namespace DecreasingFilteredObject.Hom

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : DecreasingFilteredObject C}

/-- The page-`r` cycle representative of a filtered morphism `f : X ⟶ Y` at filtration index
`p`: `(X.filtration.stage p ⊓ (Subobject.pullback f.hom).obj
(Y.filtration.stage (p + r))) ⊔ X.filtration.stage (p + 1)`. -/
@[stacks 012F "cycle representative of a filtered morphism"]
def cycleRepresentative (f : X ⟶ Y) (r : ℕ) (p : ℤ) : Subobject X.obj :=
  (X.filtration.stage p ⊓
      (Subobject.pullback f.hom).obj (Y.filtration.stage (p + r))) ⊔
    X.filtration.stage (p + 1)

/-- The page-`r` boundary representative of a filtered morphism `f : X ⟶ Y` at filtration
index `p`: `(Y.filtration.stage p ⊓ imageSubobject
((X.filtration.stage (p - r + 1)).arrow ≫ f.hom)) ⊔ Y.filtration.stage (p + 1)`. -/
@[stacks 012F "boundary representative of a filtered morphism"]
def boundaryRepresentative (f : X ⟶ Y) (r : ℕ) (p : ℤ) : Subobject Y.obj :=
  (Y.filtration.stage p ⊓
      imageSubobject
        ((X.filtration.stage (p - r + 1)).arrow ≫ f.hom)) ⊔
    Y.filtration.stage (p + 1)

/-- The intrinsic cycle representative `f.kernelRepresentative p`. -/
@[stacks 012F "intrinsic cycle representative of a filtered morphism"]
def kernelRepresentative (f : X ⟶ Y) (p : ℤ) : Subobject X.obj :=
  (kernelSubobject f.hom ⊓ X.filtration.stage p) ⊔ X.filtration.stage (p + 1)

/-- The intrinsic boundary representative `f.imageRepresentative p`. -/
@[stacks 012F "intrinsic boundary representative of a filtered morphism"]
def imageRepresentative (f : X ⟶ Y) (p : ℤ) : Subobject Y.obj :=
  (imageSubobject f.hom ⊓ Y.filtration.stage p) ⊔ Y.filtration.stage (p + 1)

/-! ## Finite-page representatives of a composable pair -/

namespace Page

variable {X0 X1 X2 X3 Y0 Y1 Y2 Y3 Z0 Z1 Z2 : DecreasingFilteredObject C}

/-- The strict part of the page-`r` cycle representative of `f`, before adjoining the
filtration-negligible summand in degree `p + 1`. -/
@[stacks 012F "strict cycle representative of a filtered morphism"]
def strictCycle (f : X0 ⟶ X1) (r : ℕ) (p : ℤ) : Subobject X0.obj :=
  X0.filtration.stage p ⊓
    (Subobject.pullback f.hom).obj (X1.filtration.stage (p + r))

/-- The page quotient attached to a composable pair `f, g`, represented as the quotient of the
cycle representative of `g` by its intersection with the boundary representative of `f`. -/
@[stacks 012F "finite-page quotient of a composable filtered pair"]
noncomputable abbrev quotient (f : X0 ⟶ X1) (g : X1 ⟶ X2) (r : ℕ) (p : ℤ) : C :=
  Subobject.intersectionQuotient (f.boundaryRepresentative r p) (g.cycleRepresentative r p)

/-- The canonical projection from the page-cycle representative of `g` to the page quotient of
the composable pair `f, g`. -/
@[stacks 012F "finite-page quotient projection of a composable filtered pair"]
noncomputable abbrev toQuotient (f : X0 ⟶ X1) (g : X1 ⟶ X2) (r : ℕ) (p : ℤ) :
    (g.cycleRepresentative r p : C) ⟶ quotient f g r p :=
  Subobject.IntersectionQuotient.π (f.boundaryRepresentative r p) (g.cycleRepresentative r p)

/-- The canonical map from strict page cycles to the page quotient.  It is the correct source
cover for describing a page differential: the summand `F^(p + 1)` is already killed in the
quotient, so no raw differential on the enlarged cycle representative is required. -/
@[stacks 012F "strict-cycle cover of a finite-page quotient"]
noncomputable def strictCycleToQuotient
    (f : X0 ⟶ X1) (g : X1 ⟶ X2) (r : ℕ) (p : ℤ) :
    (strictCycle g r p : C) ⟶ quotient f g r p :=
  Subobject.ofLE (strictCycle g r p) (g.cycleRepresentative r p)
      (_root_.le_sup_left : strictCycle g r p ≤ g.cycleRepresentative r p) ≫
    toQuotient f g r p

namespace Cycle

/-- Restrict an ambient morphism to strict page-cycle representatives using a supplied
factorization certificate. -/
@[stacks 012F "map of strict finite-page cycle representatives"]
noncomputable def mapOf
    {f : X0 ⟶ X1} {g : Y0 ⟶ Y1} (a : X0.obj ⟶ Y0.obj)
    (h_factors : (strictCycle g r p).Factors ((strictCycle f r p).arrow ≫ a)) :
    (strictCycle f r p : C) ⟶ (strictCycle g r p : C) :=
  (strictCycle g r p).factorThru ((strictCycle f r p).arrow ≫ a) h_factors

end Cycle

namespace Map

/-- Construct a map between page quotients of two composable filtered pairs from a coherent
square between their cycle and boundary-cycle intersection representatives.  The coherence is
an explicit input, so the resulting non-Prop datum does not depend on a deferred proof. -/
@[stacks 012F "map of finite-page quotients of composable filtered pairs"]
noncomputable def map
    {f0 : X0 ⟶ X1} {f1 : X1 ⟶ X2} {g0 : Y0 ⟶ Y1} {g1 : Y1 ⟶ Y2}
    (intersection :
      ((f0.boundaryRepresentative r p ⊓ f1.cycleRepresentative r p : Subobject X1.obj) : C) ⟶
        ((g0.boundaryRepresentative r p ⊓ g1.cycleRepresentative r p : Subobject Y1.obj) : C))
    (cycle : (f1.cycleRepresentative r p : C) ⟶ (g1.cycleRepresentative r p : C))
    (h_comm :
      Subobject.ofLE (f0.boundaryRepresentative r p ⊓ f1.cycleRepresentative r p)
          (f1.cycleRepresentative r p) _root_.inf_le_right ≫ cycle =
        intersection ≫
          Subobject.ofLE (g0.boundaryRepresentative r p ⊓ g1.cycleRepresentative r p)
            (g1.cycleRepresentative r p) _root_.inf_le_right) :
    quotient f0 f1 r p ⟶ quotient g0 g1 r p :=
  Subobject.IntersectionQuotient.map intersection cycle h_comm

/-- A map between page quotients is induced by a filtered middle morphism when it lifts to the
corresponding cycle representatives and descends through their boundary-cycle intersections. -/
@[stacks 012F "induced map of finite-page quotients of composable filtered pairs"]
def IsInduced
    {f0 : X0 ⟶ X1} {f1 : X1 ⟶ X2} {g0 : Y0 ⟶ Y1} {g1 : Y1 ⟶ Y2}
    (a : X1 ⟶ Y1) (r : ℕ) (p : ℤ)
    (γ : quotient f0 f1 r p ⟶ quotient g0 g1 r p) : Prop :=
  ∃ cycle : (f1.cycleRepresentative r p : C) ⟶ (g1.cycleRepresentative r p : C),
    cycle ≫ (g1.cycleRepresentative r p).arrow =
      (f1.cycleRepresentative r p).arrow ≫ a.hom ∧
      Subobject.IntersectionQuotient.IsInduced cycle γ

namespace IsInduced

end IsInduced

end Map

namespace Differential

/-- Restrict a middle morphism to strict page-cycle representatives using an explicit
factorization certificate. -/
@[stacks 012F "strict finite-page differential map"]
noncomputable def strictMapOf
    {f : X1 ⟶ X2} {g : X2 ⟶ X3} {r : ℕ} {p : ℤ}
    (h_factors : (strictCycle g r (p + r)).Factors
      ((strictCycle f r p).arrow ≫ f.hom)) :
    (strictCycle f r p : C) ⟶ (strictCycle g r (p + r) : C) :=
  (strictCycle g r (p + r)).factorThru ((strictCycle f r p).arrow ≫ f.hom) h_factors

/-- A page-quotient morphism is represented by the underlying middle morphism on strict cycle
representatives.  This is the quotient/roof formulation appropriate for page differentials; it
does not require the raw morphism to preserve the enlarged cycle representatives. -/
@[stacks 012F "strict-cycle representation of a finite-page differential"]
def IsRepresented
    {f0 : X0 ⟶ X1} {f1 : X1 ⟶ X2} {f2 : X2 ⟶ X3}
    (r : ℕ) (p : ℤ)
    (δ : quotient f0 f1 r p ⟶ quotient f1 f2 r (p + r)) : Prop :=
  ∃ h_factors : (strictCycle f2 r (p + r)).Factors
      ((strictCycle f1 r p).arrow ≫ f1.hom),
    strictCycleToQuotient f0 f1 r p ≫ δ =
      strictMapOf h_factors ≫ strictCycleToQuotient f1 f2 r (p + r)

namespace IsRepresented

end IsRepresented

end Differential

end Page

section CycleLimitRepresentatives

variable [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]

/-- The eventual cycle representative, characterized as the infimum of all finite cycle
representatives. -/
@[stacks 012I "canonical eventual cycle representative"]
noncomputable def eventualCycleRepresentative (f : X ⟶ Y) (p : ℤ) : Subobject X.obj :=
  Subobject.sInf.{v} (Set.range fun r : ℕ ↦ f.cycleRepresentative r p)

namespace Representative

namespace Cycle

end Cycle

end Representative

end CycleLimitRepresentatives

section BoundaryLimitRepresentatives

variable [LocallySmall.{v} C] [WellPowered.{v} C] [HasCoproducts.{v} C]

/-- The eventual boundary representative, characterized as the supremum of all finite boundary
representatives. -/
@[stacks 012I "canonical eventual boundary representative"]
noncomputable def eventualBoundaryRepresentative (f : X ⟶ Y) (p : ℤ) : Subobject Y.obj :=
  Subobject.sSup.{v} (Set.range fun r : ℕ ↦ f.boundaryRepresentative r p)

namespace Representative

namespace Boundary

end Boundary

end Representative

end BoundaryLimitRepresentatives

end DecreasingFilteredObject.Hom

end CategoryTheory
