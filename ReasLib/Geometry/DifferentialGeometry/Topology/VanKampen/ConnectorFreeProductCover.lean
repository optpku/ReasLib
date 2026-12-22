/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
Source: https://github.com/qinz1yang/differential-geometry
-/
import ReasLib.Geometry.DifferentialGeometry.Topology.FundamentalGroup.BasepointChange
import ReasLib.Geometry.DifferentialGeometry.Topology.VanKampen.HomotopyEquivalentFreeProductCover

set_option autoImplicit false

open Set
open scoped ContinuousMap

universe u

namespace DifferentialGeometry.Topology.VanKampen

noncomputable def fundamentalGroupSourceFactorEquivOfConnectors
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (βU : Path (subsetBasepoint U x₀ hx₀.1) (eU k₀))
    (eV : L ≃ₕ V) (βV : Path (subsetBasepoint V x₀ hx₀.2) (eV l₀)) :
    ∀ i, fundamentalGroupSourceFactor k₀ l₀ i ≃*
      fundamentalGroupFactor U V x₀ hx₀ i
  | false =>
      (DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
        eU k₀ (eU k₀) rfl).trans
        (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βU)
  | true =>
      (DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
        eV l₀ (eV l₀) rfl).trans
        (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βV)

theorem fundamentalGroupSourceFactorEquivOfConnectors_false_toMonoidHom
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (βU : Path (subsetBasepoint U x₀ hx₀.1) (eU k₀))
    (eV : L ≃ₕ V) (βV : Path (subsetBasepoint V x₀ hx₀.2) (eV l₀)) :
    (↑(fundamentalGroupSourceFactorEquivOfConnectors
      U V x₀ hx₀ k₀ l₀ eU βU eV βV false) :
        FundamentalGroup K k₀ →*
          FundamentalGroup U (subsetBasepoint U x₀ hx₀.1)) =
      (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βU).toMonoidHom.comp
        (FundamentalGroup.mapOfEq eU.toFun rfl) := by
  rfl

theorem fundamentalGroupSourceFactorEquivOfConnectors_true_toMonoidHom
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (βU : Path (subsetBasepoint U x₀ hx₀.1) (eU k₀))
    (eV : L ≃ₕ V) (βV : Path (subsetBasepoint V x₀ hx₀.2) (eV l₀)) :
    (↑(fundamentalGroupSourceFactorEquivOfConnectors
      U V x₀ hx₀ k₀ l₀ eU βU eV βV true) :
        FundamentalGroup L l₀ →*
          FundamentalGroup V (subsetBasepoint V x₀ hx₀.2)) =
      (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βV).toMonoidHom.comp
        (FundamentalGroup.mapOfEq eV.toFun rfl) := by
  rfl

noncomputable def fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (βU : Path (subsetBasepoint U x₀ hx₀.1) (eU k₀))
    (eV : L ≃ₕ V) (βV : Path (subsetBasepoint V x₀ hx₀.2) (eV l₀))
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    fundamentalGroupSourceFreeProduct k₀ l₀ ≃* FundamentalGroup X x₀ :=
  (DifferentialGeometry.Algebra.Group.coprodIMulEquiv
      (fundamentalGroupSourceFactor k₀ l₀)
      (fundamentalGroupFactor U V x₀ hx₀)
      (fundamentalGroupSourceFactorEquivOfConnectors
        U V x₀ hx₀ k₀ l₀ eU βU eV βV)).trans
    (fundamentalGroupEquivFreeProduct U V hU hV hcover x₀ hx₀)

theorem fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors_comp_left
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (βU : Path (subsetBasepoint U x₀ hx₀.1) (eU k₀))
    (eV : L ≃ₕ V) (βV : Path (subsetBasepoint V x₀ hx₀.2) (eV l₀))
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    (↑(fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors
      U V hU hV hcover x₀ hx₀ k₀ l₀ eU βU eV βV) :
        fundamentalGroupSourceFreeProduct k₀ l₀ →* FundamentalGroup X x₀).comp
      (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor k₀ l₀) (i := false)) =
      (fundamentalGroupToAmbient U x₀ hx₀.1).hom.comp
        ((DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βU).toMonoidHom.comp
          (FundamentalGroup.mapOfEq eU.toFun rfl)) := by
  apply MonoidHom.ext
  intro g
  have hfactor := DFunLike.congr_fun
    (DifferentialGeometry.Algebra.Group.coprodIMulEquiv_comp_of
      (fundamentalGroupSourceFactor k₀ l₀) (fundamentalGroupFactor U V x₀ hx₀)
      (fundamentalGroupSourceFactorEquivOfConnectors U V x₀ hx₀ k₀ l₀ eU βU eV βV) false) g
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hfactor
  refine (congrArg (fundamentalGroupEquivFreeProduct U V hU hV hcover x₀ hx₀) hfactor).trans ?_
  have hmap := DFunLike.congr_fun
    (fundamentalGroupSourceFactorEquivOfConnectors_false_toMonoidHom
      U V x₀ hx₀ k₀ l₀ eU βU eV βV) g
  refine (congrArg (fun a : FundamentalGroup U (subsetBasepoint U x₀ hx₀.1) =>
    fundamentalGroupEquivFreeProduct U V hU hV hcover x₀ hx₀
      (Monoid.CoprodI.of (M := fundamentalGroupFactor U V x₀ hx₀) (i := false) a))
    hmap).trans ?_
  have hcomp := DFunLike.congr_fun
    (fundamentalGroupEquivFreeProduct_comp_left U V hU hV hcover x₀ hx₀)
    (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βU
      (FundamentalGroup.mapOfEq eU.toFun rfl g))
  simpa only [MonoidHom.comp_apply, fundamentalGroupFreeProductLeft,
    GrpCat.hom_ofHom, MulEquiv.coe_toMonoidHom] using hcomp

theorem fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors_comp_right
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (βU : Path (subsetBasepoint U x₀ hx₀.1) (eU k₀))
    (eV : L ≃ₕ V) (βV : Path (subsetBasepoint V x₀ hx₀.2) (eV l₀))
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    (↑(fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors
      U V hU hV hcover x₀ hx₀ k₀ l₀ eU βU eV βV) :
        fundamentalGroupSourceFreeProduct k₀ l₀ →* FundamentalGroup X x₀).comp
      (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor k₀ l₀) (i := true)) =
      (fundamentalGroupToAmbient V x₀ hx₀.2).hom.comp
        ((DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βV).toMonoidHom.comp
          (FundamentalGroup.mapOfEq eV.toFun rfl)) := by
  apply MonoidHom.ext
  intro g
  have hfactor := DFunLike.congr_fun
    (DifferentialGeometry.Algebra.Group.coprodIMulEquiv_comp_of
      (fundamentalGroupSourceFactor k₀ l₀) (fundamentalGroupFactor U V x₀ hx₀)
      (fundamentalGroupSourceFactorEquivOfConnectors U V x₀ hx₀ k₀ l₀ eU βU eV βV) true) g
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hfactor
  refine (congrArg (fundamentalGroupEquivFreeProduct U V hU hV hcover x₀ hx₀) hfactor).trans ?_
  have hmap := DFunLike.congr_fun
    (fundamentalGroupSourceFactorEquivOfConnectors_true_toMonoidHom
      U V x₀ hx₀ k₀ l₀ eU βU eV βV) g
  refine (congrArg (fun a : FundamentalGroup V (subsetBasepoint V x₀ hx₀.2) =>
    fundamentalGroupEquivFreeProduct U V hU hV hcover x₀ hx₀
      (Monoid.CoprodI.of (M := fundamentalGroupFactor U V x₀ hx₀) (i := true) a))
    hmap).trans ?_
  have hcomp := DFunLike.congr_fun
    (fundamentalGroupEquivFreeProduct_comp_right U V hU hV hcover x₀ hx₀)
    (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βV
      (FundamentalGroup.mapOfEq eV.toFun rfl g))
  simpa only [MonoidHom.comp_apply, fundamentalGroupFreeProductRight,
    GrpCat.hom_ofHom, MulEquiv.coe_toMonoidHom] using hcomp

end DifferentialGeometry.Topology.VanKampen
