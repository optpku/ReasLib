/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.FundamentalGroup.Wedge
public import ReasLib.Topology.Circle.StandardLoopClass
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Topology.Algebra.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fundamental group of a wedge of circles

`Circle.wedge ι` is the coproduct of copies of the circle based at `1).
Its fundamental group is the free group on `ι`. The comparison
`Circle.wedgeFundamentalGroupComparison` sends each generator to the class of the
positive once-around loop in its summand.

The proof cuts each circle at its antipode to obtain a neighborhood that contracts
while fixing the basepoint, then applies the free product theorem for wedge sums.
-/

open CategoryTheory Limits
open unitInterval
open scoped unitInterval

noncomputable section

namespace Circle

/-- The circle with its usual basepoint `1`, viewed as an object of the category of based spaces. -/
public abbrev basedSpace : Under (⊤_ TopCat) :=
  Under.mk (TopCat.terminalIsoPUnit.hom ≫ TopCat.ofHom (ContinuousMap.const PUnit (1 : Circle)))

/-- The chosen basepoint of `basedSpace` is the unit point of `Circle`. -/
-- Proof sketch: evaluate the defining composite `⊤ ⟶ PUnit ⟶ Circle` at the unique point of the
-- terminal space.
@[simp] public theorem underTopBasepoint_basedSpace :
    underTopBasepoint basedSpace = (1 : Circle) := by
  rfl

/-- The wedge sum of `ι` copies of the based circle. -/
public abbrev wedge (ι : Type 0) : Under (⊤_ TopCat) :=
  ∐ (fun _ : ι ↦ basedSpace)

/-- The wedge of circles is the coproduct of the constant family of based circles. -/
-- Proof sketch: unfold `wedge`; it was defined to be this coproduct in
-- `Under (⊤_ TopCat)`.
public theorem wedge_def (ι : Type 0) :
    wedge ι = ∐ (fun _ : ι ↦ basedSpace) :=
  rfl

/-- The period of the angular parametrization of the circle is positive. -/
private theorem two_pi_pos_fact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The open interval chart used to cut the circle at one point. -/
private abbrev circle_chart_domain : Set ℝ :=
  Set.Ioo (-Real.pi) (-Real.pi + 2 * Real.pi)

/-- The interval chart contains the angle `0`. -/
private theorem zero_mem_circle_chart_domain :
    (0 : ℝ) ∈ circle_chart_domain := by
  -- The standard basepoint angle lies strictly between `-π` and `π`.
  constructor
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- The interval chart basepoint corresponding to the circle point
`1`. -/
private def circle_chart_basepoint : circle_chart_domain :=
  ⟨0, zero_mem_circle_chart_domain⟩

/-- The missing point in the circle chart is the image of `-π`. -/
private abbrev circle_chart_removed_point : Circle :=
  AddCircle.homeomorphCircle' (-Real.pi : AddCircle (2 * Real.pi))

/-- The removed chart point is also `exp π`, so it is not the basepoint
`1`. -/
private theorem circle_chart_removed_point_eq_exp_pi :
    circle_chart_removed_point = Circle.exp Real.pi := by
  -- The two arguments differ by one full turn.
  change Circle.exp (-Real.pi) = Circle.exp Real.pi
  exact Circle.exp_eq_exp.mpr ⟨-1, by ring_nf⟩

/-- The circle basepoint `1` is not the chart cut point. -/
private theorem one_ne_circle_chart_removed_point :
    (1 : Circle) ≠ circle_chart_removed_point := by
  -- The cut point has argument `π`, while the basepoint has argument `0`.
  rw [circle_chart_removed_point_eq_exp_pi]
  intro h
  have hpi_lt : -Real.pi < Real.pi := by
    linarith [Real.pi_pos]
  have harg_exp : ((↑(Circle.exp Real.pi) : ℂ).arg) = Real.pi := by
    simpa using Circle.arg_exp hpi_lt le_rfl
  have hcoe : ((↑(Circle.exp Real.pi) : ℂ)) = 1 := by
    simpa using (congrArg (fun z : Circle ↦ (z : ℂ)) h).symm
  have harg_one : ((↑(Circle.exp Real.pi) : ℂ).arg) = 0 := by
    simpa [hcoe] using (Complex.arg_one : Complex.arg (1 : ℂ) = 0)
  linarith [Real.pi_pos, harg_exp, harg_one]

/-- The circle punctured at the chart cut point, based at `1`. -/
private def circle_cut_basepoint : {z : Circle | z ≠ circle_chart_removed_point} :=
  ⟨1, one_ne_circle_chart_removed_point⟩

/-- The additive-circle chart is a homeomorphism from the interval to
the punctured additive circle. -/
private noncomputable def circle_chart_addCircle_homeomorph :
    circle_chart_domain ≃ₜ
      {x : AddCircle (2 * Real.pi) | x ≠ (-Real.pi : AddCircle (2 * Real.pi))} :=
  (AddCircle.openPartialHomeomorphCoe (p := 2 * Real.pi) (a := -Real.pi)
    (hp := two_pi_pos_fact)).toHomeomorphSourceTarget

/-- The circle homeomorphism preserves the puncture condition. -/
private theorem circle_cut_membership_iff
    (x : AddCircle (2 * Real.pi)) :
    x ≠ (-Real.pi : AddCircle (2 * Real.pi)) ↔
      AddCircle.homeomorphCircle' x ≠ circle_chart_removed_point := by
  constructor <;> intro hx hEq
  · -- Injectivity of the global circle homeomorphism transports the puncture condition.
    apply hx
    exact AddCircle.homeomorphCircle'.injective (by simpa [circle_chart_removed_point] using hEq)
  · -- The converse uses the same injectivity after applying the homeomorphism to the equality.
    apply hx
    simpa [circle_chart_removed_point] using congrArg AddCircle.homeomorphCircle' hEq

/-- The additive-circle puncture identifies with the corresponding
punctured circle. -/
private noncomputable def circle_cut_homeomorph :
    {x : AddCircle (2 * Real.pi) | x ≠ (-Real.pi : AddCircle (2 * Real.pi))} ≃ₜ
      {z : Circle | z ≠ circle_chart_removed_point} :=
  (AddCircle.homeomorphCircle').subtype circle_cut_membership_iff

/-- The interval chart identifies the punctured circle with an open
interval. -/
private noncomputable def circle_chart_to_circle_cut :
    circle_chart_domain ≃ₜ {z : Circle | z ≠ circle_chart_removed_point} :=
  circle_chart_addCircle_homeomorph.trans circle_cut_homeomorph

/-- The angle `0` maps to the circle basepoint `1`. -/
private theorem circle_chart_to_circle_cut_basepoint :
    circle_chart_to_circle_cut circle_chart_basepoint = circle_cut_basepoint := by
  -- The chart sends `0` to the additive-circle identity, hence to `1 ∈ Circle`.
  apply Subtype.ext
  change AddCircle.homeomorphCircle'
      ((circle_chart_addCircle_homeomorph circle_chart_basepoint : AddCircle (2 * Real.pi))) = 1
  rw [show
      (circle_chart_addCircle_homeomorph circle_chart_basepoint : AddCircle (2 * Real.pi)) = 0 by
        rfl]
  simpa using (AddCircle.homeomorphCircle'_apply_mk (0 : ℝ)).trans Circle.exp_zero

/-- The inverse chart sends the punctured-circle basepoint back to
angle `0`. -/
private theorem circle_chart_to_circle_cut_symm_basepoint :
    circle_chart_to_circle_cut.symm circle_cut_basepoint = circle_chart_basepoint := by
  -- Apply injectivity to the already identified image of `0`.
  apply circle_chart_to_circle_cut.injective
  rw [circle_chart_to_circle_cut.apply_symm_apply, circle_chart_to_circle_cut_basepoint]

/-- The open interval contracts linearly to the angle `0`, fixing that
point throughout the homotopy. -/
private theorem circle_chart_contraction :
    (ContinuousMap.id circle_chart_domain).HomotopicRel
      (ContinuousMap.const circle_chart_domain circle_chart_basepoint)
      {circle_chart_basepoint} := by
  refine ⟨{
    toHomotopy := {
      toFun := fun p ↦
        ⟨AffineMap.lineMap p.2.1 0 p.1.1,
          (convex_Ioo (𝕜 := ℝ) (-Real.pi) (-Real.pi + 2 * Real.pi)).lineMap_mem
            p.2.2 zero_mem_circle_chart_domain p.1.2⟩
      continuous_toFun := by
        -- The straight-line contraction is continuous in both the time and spatial variables.
        refine Continuous.subtype_mk ?_ fun p ↦
          (convex_Ioo (𝕜 := ℝ) (-Real.pi) (-Real.pi + 2 * Real.pi)).lineMap_mem
            p.2.2 zero_mem_circle_chart_domain p.1.2
        simp only [AffineMap.lineMap_apply_ring']
        fun_prop
      map_zero_left := by
        -- At time `0`, the line segment starts at the original point.
        intro x
        apply Subtype.ext
        exact AffineMap.lineMap_apply_zero x.1 0
      map_one_left := by
        -- At time `1`, the segment has collapsed to the chosen basepoint angle.
        intro x
        apply Subtype.ext
        exact AffineMap.lineMap_apply_one x.1 0
    }
    prop' := by
      -- The chosen basepoint angle stays fixed during the entire contraction.
      intro t x hx
      have hx' : x = circle_chart_basepoint := by
        simpa only [Set.mem_singleton_iff] using hx
      subst hx'
      apply Subtype.ext
      change AffineMap.lineMap (0 : ℝ) 0 t.1 = 0
      simp
  }⟩

/-- Transport the interval contraction across the chart to contract
the punctured circle to the basepoint `1`, fixing that basepoint. -/
private theorem circle_cut_contraction :
    (ContinuousMap.id {z : Circle | z ≠ circle_chart_removed_point}).HomotopicRel
      (ContinuousMap.const {z : Circle | z ≠ circle_chart_removed_point} circle_cut_basepoint)
      {circle_cut_basepoint} := by
  obtain ⟨H⟩ := circle_chart_contraction
  refine ⟨{
    toHomotopy := {
      toFun := fun p ↦
        circle_chart_to_circle_cut (H.toHomotopy (p.1, circle_chart_to_circle_cut.symm p.2))
      continuous_toFun := by
        -- We precompose the interval contraction with the inverse chart and postcompose with the
        -- chart itself.
        have hpre :
            Continuous fun p : I × {z : Circle | z ≠ circle_chart_removed_point} ↦
              (p.1, circle_chart_to_circle_cut.symm p.2) := by
          fun_prop
        exact circle_chart_to_circle_cut.continuous.comp
          (H.toHomotopy.continuous.comp hpre)
      map_zero_left := by
        -- Time `0` becomes chart followed by inverse chart, hence the identity.
        intro x
        have hzero := congrArg circle_chart_to_circle_cut
          (H.toHomotopy.map_zero_left (circle_chart_to_circle_cut.symm x))
        exact hzero.trans (circle_chart_to_circle_cut.apply_symm_apply x)
      map_one_left := by
        -- Time `1` becomes the transported constant point.
        intro x
        have hone := congrArg circle_chart_to_circle_cut
          (H.toHomotopy.map_one_left (circle_chart_to_circle_cut.symm x))
        exact hone.trans circle_chart_to_circle_cut_basepoint
    }
    prop' := by
      -- The transported homotopy still fixes the basepoint, because the interval contraction does.
      intro t x hx
      have hx' : x = circle_cut_basepoint := by
        simpa only [Set.mem_singleton_iff] using hx
      subst hx'
      have hfix :
          H.toHomotopy (t, circle_chart_to_circle_cut.symm circle_cut_basepoint) =
            circle_chart_basepoint := by
        rw [circle_chart_to_circle_cut_symm_basepoint]
        exact H.eq_fst t (by simp : circle_chart_basepoint ∈ ({circle_chart_basepoint} :
          Set circle_chart_domain))
      exact congrArg circle_chart_to_circle_cut hfix |>.trans circle_chart_to_circle_cut_basepoint
  }⟩

/-- The based circle has a contractible punctured neighborhood of the
basepoint `1`. -/
private theorem based_circle_has_contractible_base_neighborhood :
    has_contractible_base_neighborhood basedSpace := by
  have hopen : IsOpen {z : Circle | z ≠ circle_chart_removed_point} :=
    isOpen_compl_singleton
  refine ⟨⟨_, hopen⟩,
    one_ne_circle_chart_removed_point, ?_, circle_cut_contraction⟩
  exact (contractible_iff_id_nullhomotopic _).mpr
    ⟨circle_cut_basepoint, circle_cut_contraction.homotopic⟩

/-- The unique free generator maps to the positive loop in the circle, transported to the
basepoint of the bundled based space. -/
private noncomputable abbrev based_circle_freeGroupUnit_to_pi1 :
    FreeGroup Unit →* FundamentalGroup basedSpace.right (underTopBasepoint basedSpace) :=
  (FundamentalGroup.mapOfEq (ContinuousMap.id basedSpace.right)
      underTopBasepoint_basedSpace.symm).comp
    (intMulEquivFundamentalGroup.toMonoidHom.comp
      (FreeGroup.mulEquivIntOfUnique : FreeGroup Unit ≃* Multiplicative ℤ).toMonoidHom)

/-- The free group on `ι` maps to the indexed free product of the circle fundamental groups
by applying the corresponding single-circle homomorphism in each factor. -/
private noncomputable abbrev wedge_of_circles_freeGroup_to_coprod (ι : Type 0) :
    FreeGroup ι →*
      Monoid.CoprodI
        (fun _ : ι ↦ FundamentalGroup basedSpace.right (underTopBasepoint basedSpace)) :=
  (Monoid.CoprodI.lift fun i ↦
      let ofi :
          FundamentalGroup basedSpace.right (underTopBasepoint basedSpace) →*
            Monoid.CoprodI
              (fun _ : ι ↦ FundamentalGroup basedSpace.right (underTopBasepoint basedSpace)) :=
          @Monoid.CoprodI.of ι
            (fun _ : ι ↦ FundamentalGroup basedSpace.right (underTopBasepoint basedSpace))
            _ i
      ofi.comp based_circle_freeGroupUnit_to_pi1).comp
    freeGroupEquivCoprodI.toMonoidHom

/-- The canonical homomorphism from the free group on `ι` to the fundamental group of the wedge of
`ι` circles sends each generator to the standard loop in the corresponding circle summand. -/
public def wedgeFundamentalGroupComparison (ι : Type 0) :
    FreeGroup ι →*
      FundamentalGroup (wedge ι).right (underTopBasepoint (wedge ι)) :=
  (wedge_fundamental_group_comparison fun _ : ι ↦ basedSpace).comp
    (wedge_of_circles_freeGroup_to_coprod ι)

/-- The comparison factors through the indexed free product of the circle fundamental groups,
using the positive-loop identification in each factor. -/
public theorem wedgeFundamentalGroupComparison_def (ι : Type 0) :
    wedgeFundamentalGroupComparison ι =
    (wedge_fundamental_group_comparison fun _ : ι ↦ basedSpace).comp
      ((Monoid.CoprodI.lift fun i ↦
        (Monoid.CoprodI.of
          (M := fun _ : ι ↦ FundamentalGroup basedSpace.right (underTopBasepoint basedSpace))
          (i := i)).comp
          ((FundamentalGroup.mapOfEq (ContinuousMap.id basedSpace.right)
            underTopBasepoint_basedSpace.symm).comp
            (intMulEquivFundamentalGroup.toMonoidHom.comp
              (FreeGroup.mulEquivIntOfUnique : FreeGroup Unit ≃* Multiplicative ℤ).toMonoidHom))).comp
        freeGroupEquivCoprodI.toMonoidHom) := by
  unfold wedgeFundamentalGroupComparison
  rfl

/-- A free generator maps to the positive once-around loop in its circle summand. -/
public theorem wedgeFundamentalGroupComparison_of (ι : Type 0) (i : ι) :
    wedgeFundamentalGroupComparison ι (FreeGroup.of i) =
      (fundamentalGroupFunctor.map (Sigma.ι (fun _ : ι ↦ basedSpace) i)).hom
        (FundamentalGroup.mapOfEq (ContinuousMap.id basedSpace.right)
          underTopBasepoint_basedSpace.symm (standardLoopClass 1)) := by
  change wedge_fundamental_group_comparison (fun _ : ι ↦ basedSpace)
    (wedge_of_circles_freeGroup_to_coprod ι (FreeGroup.of i)) = _
  have hfree : freeGroupEquivCoprodI (FreeGroup.of i) =
      Monoid.CoprodI.of (M := fun _ : ι ↦ FreeGroup Unit) (i := i) (FreeGroup.of ()) := by
    simp [freeGroupEquivCoprodI]
  have hunit : based_circle_freeGroupUnit_to_pi1 (FreeGroup.of ()) =
      FundamentalGroup.mapOfEq (ContinuousMap.id basedSpace.right)
        underTopBasepoint_basedSpace.symm (standardLoopClass 1) := by
    change FundamentalGroup.mapOfEq (ContinuousMap.id basedSpace.right)
      underTopBasepoint_basedSpace.symm
      (intMulEquivFundamentalGroup (FreeGroup.mulEquivIntOfUnique (FreeGroup.of ()))) = _
    rw [intMulEquivFundamentalGroup_apply]
    rfl
  simp only [wedge_of_circles_freeGroup_to_coprod, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, hfree, Monoid.CoprodI.lift_of, hunit]
  exact congrArg (fun f ↦ f
    (FundamentalGroup.mapOfEq (ContinuousMap.id basedSpace.right)
      underTopBasepoint_basedSpace.symm (standardLoopClass 1)))
    (FundamentalGroup.of_comp_wedgeComparison (fun _ : ι ↦ basedSpace) i)

/-- Transport from `1` to the evaluated basepoint and back is the identity on `π₁(Circle, 1)`. -/
private theorem mapOfEq_comp_symm :
    (FundamentalGroup.mapOfEq (ContinuousMap.id basedSpace.right)
        underTopBasepoint_basedSpace).comp
      (FundamentalGroup.mapOfEq (ContinuousMap.id basedSpace.right)
        underTopBasepoint_basedSpace.symm) =
      MonoidHom.id (FundamentalGroup Circle (1 : Circle)) := by
  refine Eq.trans ?_ ((FundamentalGroup.mapOfEq_rfl (f := ContinuousMap.id Circle)
    (1 : Circle)).symm.trans (fundamentalGroupMap_id (1 : Circle)))
  exact (FundamentalGroup.mapOfEq_comp (ContinuousMap.id Circle) (ContinuousMap.id Circle)
    (x := (1 : Circle)) (y := underTopBasepoint basedSpace) (z := (1 : Circle))
    underTopBasepoint_basedSpace.symm underTopBasepoint_basedSpace).symm

/-- Transport from the evaluated basepoint to `1` and back is the identity on the
fundamental group of the based circle. -/
private theorem mapOfEq_symm_comp :
    (FundamentalGroup.mapOfEq (ContinuousMap.id basedSpace.right)
        underTopBasepoint_basedSpace.symm).comp
      (FundamentalGroup.mapOfEq (ContinuousMap.id basedSpace.right)
        underTopBasepoint_basedSpace) =
      MonoidHom.id
        (FundamentalGroup basedSpace.right (underTopBasepoint basedSpace)) := by
  refine Eq.trans ?_ ((FundamentalGroup.mapOfEq_rfl (f := ContinuousMap.id Circle)
    (underTopBasepoint basedSpace)).symm.trans
      (fundamentalGroupMap_id (underTopBasepoint basedSpace)))
  exact (FundamentalGroup.mapOfEq_comp (ContinuousMap.id Circle) (ContinuousMap.id Circle)
    (x := underTopBasepoint basedSpace) (y := (1 : Circle))
    (z := underTopBasepoint basedSpace)
    underTopBasepoint_basedSpace underTopBasepoint_basedSpace.symm).symm

/-- Transport between the two circle basepoints is a group
equivalence. -/
private noncomputable def circle_basepoint_equiv :
    FundamentalGroup Circle (1 : Circle) ≃*
      FundamentalGroup basedSpace.right (underTopBasepoint basedSpace) :=
  MonoidHom.toMulEquiv
    (FundamentalGroup.mapOfEq (ContinuousMap.id basedSpace.right)
      underTopBasepoint_basedSpace.symm)
    (FundamentalGroup.mapOfEq (ContinuousMap.id basedSpace.right)
      underTopBasepoint_basedSpace)
    mapOfEq_comp_symm
    mapOfEq_symm_comp

/-- One circle contributes one free-group generator. -/
private noncomputable def based_circle_freeGroupUnit_equiv :
    FreeGroup Unit ≃* FundamentalGroup basedSpace.right (underTopBasepoint basedSpace) :=
  FreeGroup.mulEquivIntOfUnique.trans
    (intMulEquivFundamentalGroup.trans
      circle_basepoint_equiv)

/-- The single-circle comparison map is an isomorphism. -/
private theorem based_circle_freeGroupUnit_to_pi1_isIso :
    IsIso (GrpCat.ofHom based_circle_freeGroupUnit_to_pi1) := by
  -- The map was defined as the monoid hom underlying the explicit group equivalence above.
  change IsIso (GrpCat.ofHom based_circle_freeGroupUnit_equiv.toMonoidHom)
  exact (MulEquiv.toGrpIso
    (X := GrpCat.of (FreeGroup Unit))
    (Y := GrpCat.of (FundamentalGroup basedSpace.right (underTopBasepoint basedSpace)))
    based_circle_freeGroupUnit_equiv).isIso_hom

/-- The inverse of the single-circle equivalence composed with the forward map is the
identity on `FreeGroup Unit`. -/
private theorem based_circle_freeGroupUnit_symm_comp :
    based_circle_freeGroupUnit_equiv.symm.toMonoidHom.comp
      based_circle_freeGroupUnit_equiv.toMonoidHom =
      MonoidHom.id (FreeGroup Unit) := by
  ext u
  simpa using based_circle_freeGroupUnit_equiv.left_inv (FreeGroup.of u)

/-- The single-circle equivalence composed with its inverse is the identity on the
circle fundamental group. -/
private theorem based_circle_freeGroupUnit_comp_symm :
    based_circle_freeGroupUnit_equiv.toMonoidHom.comp
      based_circle_freeGroupUnit_equiv.symm.toMonoidHom =
      MonoidHom.id
        (FundamentalGroup basedSpace.right (underTopBasepoint basedSpace)) := by
  apply MonoidHom.ext
  intro u
  exact based_circle_freeGroupUnit_equiv.apply_symm_apply u

/-- Lift the single-circle equivalence into the indexed free product. -/
private noncomputable def wedge_of_circles_coprod_map (ι : Type 0) :
    Monoid.CoprodI (fun _ : ι ↦ FreeGroup Unit) →*
      Monoid.CoprodI
        (fun _ : ι ↦ FundamentalGroup basedSpace.right (underTopBasepoint basedSpace)) :=
  Monoid.CoprodI.lift fun i ↦
    let ofi :
        FundamentalGroup basedSpace.right (underTopBasepoint basedSpace) →*
          Monoid.CoprodI
            (fun _ : ι ↦ FundamentalGroup basedSpace.right (underTopBasepoint basedSpace)) :=
      @Monoid.CoprodI.of ι
        (fun _ : ι ↦ FundamentalGroup basedSpace.right (underTopBasepoint basedSpace))
        _ i
    ofi.comp based_circle_freeGroupUnit_equiv.toMonoidHom

/-- The indexed free product of the circle groups maps to the free product of the
one-generator groups by lifting the inverse of each single-circle equivalence. -/
private noncomputable def wedge_of_circles_coprod_inv (ι : Type 0) :
    Monoid.CoprodI
        (fun _ : ι ↦ FundamentalGroup basedSpace.right (underTopBasepoint basedSpace)) →*
      Monoid.CoprodI (fun _ : ι ↦ FreeGroup Unit) :=
  Monoid.CoprodI.lift fun i ↦
    let ofi :
        FreeGroup Unit →* Monoid.CoprodI (fun _ : ι ↦ FreeGroup Unit) :=
      @Monoid.CoprodI.of ι (fun _ : ι ↦ FreeGroup Unit) _ i
    ofi.comp based_circle_freeGroupUnit_equiv.symm.toMonoidHom

/-- The inverse lift composed with the forward lift is the identity on the
indexed free product of the one-generator groups. -/
private theorem wedge_of_circles_coprod_inv_comp_map (ι : Type 0) :
    (wedge_of_circles_coprod_inv ι).comp (wedge_of_circles_coprod_map ι) =
      MonoidHom.id (Monoid.CoprodI (fun _ : ι ↦ FreeGroup Unit)) := by
  -- It suffices to check the equality on each coproduct summand.
  apply Monoid.CoprodI.ext_hom
  intro i
  ext u
  dsimp [wedge_of_circles_coprod_map, wedge_of_circles_coprod_inv]
  change
    (@Monoid.CoprodI.of ι (fun _ : ι ↦ FreeGroup Unit) _ i)
        (based_circle_freeGroupUnit_equiv.symm
          (based_circle_freeGroupUnit_equiv (FreeGroup.of u))) =
      (@Monoid.CoprodI.of ι (fun _ : ι ↦ FreeGroup Unit) _ i) (FreeGroup.of u)
  exact congrArg
    (@Monoid.CoprodI.of ι (fun _ : ι ↦ FreeGroup Unit) _ i)
    (based_circle_freeGroupUnit_equiv.left_inv (FreeGroup.of u))

/-- The lifted forward map also inverts the lifted inverse. -/
private theorem wedge_of_circles_coprod_map_comp_inv (ι : Type 0) :
    (wedge_of_circles_coprod_map ι).comp (wedge_of_circles_coprod_inv ι) =
      MonoidHom.id
        (Monoid.CoprodI
          (fun _ : ι ↦ FundamentalGroup basedSpace.right (underTopBasepoint basedSpace))) := by
  -- Again the universal property reduces the verification to one summand.
  apply Monoid.CoprodI.ext_hom
  intro i
  ext u
  dsimp [wedge_of_circles_coprod_map, wedge_of_circles_coprod_inv]
  change
    (@Monoid.CoprodI.of ι
        (fun _ : ι ↦ FundamentalGroup basedSpace.right (underTopBasepoint basedSpace))
        _ i)
        (based_circle_freeGroupUnit_equiv (based_circle_freeGroupUnit_equiv.symm u)) =
      (@Monoid.CoprodI.of ι
        (fun _ : ι ↦ FundamentalGroup basedSpace.right (underTopBasepoint basedSpace))
        _ i) u
  exact congrArg
    (@Monoid.CoprodI.of ι
      (fun _ : ι ↦ FundamentalGroup basedSpace.right (underTopBasepoint basedSpace))
      _ i)
    (based_circle_freeGroupUnit_equiv.right_inv u)

/-- Identify the free group on `ι` with the free product of the
individual circle groups. -/
private noncomputable def wedge_of_circles_freeGroup_equiv (ι : Type 0) :
    FreeGroup ι ≃*
      Monoid.CoprodI
        (fun _ : ι ↦ FundamentalGroup basedSpace.right (underTopBasepoint basedSpace)) :=
  freeGroupEquivCoprodI.trans
    (MonoidHom.toMulEquiv
      (wedge_of_circles_coprod_map ι)
      (wedge_of_circles_coprod_inv ι)
      (wedge_of_circles_coprod_inv_comp_map ι)
      (wedge_of_circles_coprod_map_comp_inv ι))

/-- The algebraic bridge from `FreeGroup ι` to the free product of
circle groups is an isomorphism. -/
private theorem wedge_of_circles_freeGroup_to_coprod_isIso (ι : Type 0) :
    IsIso (GrpCat.ofHom (wedge_of_circles_freeGroup_to_coprod ι)) := by
  -- The explicit monoid hom already comes from the corresponding group equivalence.
  change IsIso (GrpCat.ofHom (wedge_of_circles_freeGroup_equiv ι).toMonoidHom)
  exact (MulEquiv.toGrpIso
    (X := GrpCat.of (FreeGroup ι))
    (Y := GrpCat.of
      (Monoid.CoprodI
        (fun _ : ι ↦ FundamentalGroup basedSpace.right (underTopBasepoint basedSpace))))
    (wedge_of_circles_freeGroup_equiv ι)).isIso_hom

/-- The canonical comparison from the free group on `ι` to the fundamental group of
the wedge of `ι` based circles is bijective. -/
public theorem wedgeFundamentalGroupComparison_bijective (ι : Type 0) :
    Function.Bijective (wedgeFundamentalGroupComparison ι) := by
  have h := @wedge_fundamental_group_is_free_product ι (fun _ ↦ basedSpace)
    inferInstance (fun _ ↦ (inferInstance : PathConnectedSpace Circle))
    (fun _ ↦ based_circle_has_contractible_base_neighborhood)
  have hw : Function.Bijective (wedge_fundamental_group_comparison fun _ : ι ↦ basedSpace) :=
    @ConcreteCategory.bijective_of_isIso _ _ _ _ _ _ _ _
      (GrpCat.ofHom (wedge_fundamental_group_comparison fun _ : ι ↦ basedSpace)) h
  exact hw.comp (wedge_of_circles_freeGroup_equiv ι).bijective

/-- The canonical comparison is an isomorphism in the category of groups. -/
public instance instIsIsoWedgeFundamentalGroupComparison (ι : Type 0) :
    IsIso (GrpCat.ofHom (wedgeFundamentalGroupComparison ι)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (wedgeFundamentalGroupComparison_bijective ι)

end Circle
