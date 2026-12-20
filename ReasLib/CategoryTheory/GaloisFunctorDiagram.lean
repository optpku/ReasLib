/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.CatCommSq
public import Mathlib.CategoryTheory.Galois.Action
public import Mathlib.CategoryTheory.Galois.Topology
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.Data.List.TFAE
public import ReasLib.CategoryTheory.ObjectProperty.FiniteCoproductClosure

/-!
# Diagrams of exact functors between Galois categories

`CategoryTheory.GaloisFunctorDiagram` packages two composable exact functors
between Galois categories with chosen fiber functors. Each exact functor comes
with a continuous homomorphism of fiber functor automorphism groups in the
opposite direction. The two 2-commutative squares identify the actions obtained
by applying the exact functors with the actions obtained by restriction along
these homomorphisms.

The file also shows that the first exact functor sends the chosen terminal
object to a terminal object.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory

universe uC vC uC' vC' uC'' vC'' w

namespace CategoryTheory

/-- A chain of two 2-commutative squares induced by exact functors of Galois categories. -/
structure GaloisFunctorDiagram
    {C : Type uC} [Category.{vC} C] [GaloisCategory C]
    {C' : Type uC'} [Category.{vC'} C'] [GaloisCategory C']
    {C'' : Type uC''} [Category.{vC''} C''] [GaloisCategory C'']
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (F' : C' ⥤ FintypeCat.{w}) [FiberFunctor F']
    (F'' : C'' ⥤ FintypeCat.{w}) [FiberFunctor F''] where
  /-- The first exact functor in the displayed chain. -/
  H : C ⥤ C'
  /-- The second exact functor in the displayed chain. -/
  H' : C' ⥤ C''
  /-- The continuous homomorphism from `Aut F'` to `Aut F`. -/
  h : ContinuousMonoidHom (Aut F') (Aut F)
  /-- The continuous homomorphism from `Aut F''` to `Aut F'`. -/
  h' : ContinuousMonoidHom (Aut F'') (Aut F')
  /-- Exactness of the first functor. -/
  exactLeft : exactFunctor C C' H
  /-- Exactness of the second functor. -/
  exactRight : exactFunctor C' C'' H'
  /-- The left 2-commutative square of the displayed chain. -/
  leftSquare :
    CatCommSq H (functorToAction F) (functorToAction F')
      (Action.res FintypeCat h.toMonoidHom)
  /-- The right 2-commutative square of the displayed chain. -/
  rightSquare :
    CatCommSq H' (functorToAction F') (functorToAction F'')
      (Action.res FintypeCat h'.toMonoidHom)

/-- Construct a `GaloisFunctorDiagram` from its functors, homomorphisms, and square data. -/
def GaloisFunctorDiagram.of
    {C : Type uC} [Category.{vC} C] [GaloisCategory C]
    {C' : Type uC'} [Category.{vC'} C'] [GaloisCategory C']
    {C'' : Type uC''} [Category.{vC''} C''] [GaloisCategory C'']
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (F' : C' ⥤ FintypeCat.{w}) [FiberFunctor F']
    (F'' : C'' ⥤ FintypeCat.{w}) [FiberFunctor F'']
    (H : C ⥤ C') (H' : C' ⥤ C'')
    (h : ContinuousMonoidHom (Aut F') (Aut F))
    (h' : ContinuousMonoidHom (Aut F'') (Aut F'))
    (exactLeft : exactFunctor C C' H)
    (exactRight : exactFunctor C' C'' H')
    (leftSquare :
      CatCommSq H (functorToAction F) (functorToAction F')
        (Action.res FintypeCat h.toMonoidHom))
    (rightSquare :
      CatCommSq H' (functorToAction F') (functorToAction F'')
        (Action.res FintypeCat h'.toMonoidHom)) :
    GaloisFunctorDiagram F F' F'' :=
  { H := H
    H' := H'
    h := h
    h' := h'
    exactLeft := exactLeft
    exactRight := exactRight
    leftSquare := leftSquare
    rightSquare := rightSquare }

/-- Return the left and right squares of a `GaloisFunctorDiagram` in display order. -/
def GaloisFunctorDiagram.toSquares
    {C : Type uC} [Category.{vC} C] [GaloisCategory C]
    {C' : Type uC'} [Category.{vC'} C'] [GaloisCategory C']
    {C'' : Type uC''} [Category.{vC''} C''] [GaloisCategory C'']
    {F : C ⥤ FintypeCat.{w}} [FiberFunctor F]
    {F' : C' ⥤ FintypeCat.{w}} [FiberFunctor F']
    {F'' : C'' ⥤ FintypeCat.{w}} [FiberFunctor F'']
    (D : GaloisFunctorDiagram F F' F'') :
    CatCommSq D.H (functorToAction F) (functorToAction F')
      (Action.res FintypeCat D.h.toMonoidHom) ×
    CatCommSq D.H' (functorToAction F') (functorToAction F'')
      (Action.res FintypeCat D.h'.toMonoidHom) :=
  (D.leftSquare, D.rightSquare)

end CategoryTheory

namespace CategoryTheory.GaloisFunctorDiagram

/-- The image under the first functor of the chosen terminal object is terminal. -/
noncomputable def isTerminal_obj_top
    {C : Type uC} [Category.{vC} C] [GaloisCategory C]
    {C' : Type uC'} [Category.{vC'} C'] [GaloisCategory C']
    {C'' : Type uC''} [Category.{vC''} C''] [GaloisCategory C'']
    {F : C ⥤ FintypeCat.{w}} [FiberFunctor F]
    {F' : C' ⥤ FintypeCat.{w}} [FiberFunctor F']
    {F'' : C'' ⥤ FintypeCat.{w}} [FiberFunctor F'']
    (D : GaloisFunctorDiagram F F' F'') : IsTerminal (D.H.obj (⊤_ C)) := by
  -- Local instance justification (proof-local temporary data): Expose the finite-limit preservation component of the explicit diagram's exactness solely to construct its terminal comparison.
  letI : PreservesFiniteLimits D.H := D.exactLeft.1
  exact isLimitOfHasTerminalOfPreservesLimit D.H

end CategoryTheory.GaloisFunctorDiagram
