/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.CotangentComplex.Transitivity
public import ReasLib.RingTheory.CotangentComplex.DirectLimit
public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Defs
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.Etale.Weakly.Colimit
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence
public import ReasLib.RingTheory.Algebra.TensorProduct.Multiplication

/-!
# Vanishing of cotangent complexes

Self-Tor independence and vanishing of the cotangent complex of tensor-square
multiplication imply vanishing of the original cotangent complex. The cotangent
complex also vanishes for weakly étale maps, flat epimorphisms, localizations,
flat unramified maps, étale maps, directed colimits of vanishing maps, and
(strict) henselizations of prime localizations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace Algebra.CotangentComplex

private theorem weaklyEtale_of_isLocalization
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (S : Submonoid A) [IsLocalization S B] : Algebra.WeaklyEtale A B := by
  have h_epi : Algebra.IsEpi A B := by
    rw [Algebra.isEpi_iff_forall_one_tmul_eq]
    intro z
    obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.surj S z
    let f : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeLeft
    let g : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeRight
    change g z = f z
    apply ((IsLocalization.map_units B s).map f).mul_left_inj.mp
    have hs : f (algebraMap A B s) = g (algebraMap A B s) := by
      simp [f, g]
    calc
      g z * f (algebraMap A B s) = g (z * algebraMap A B s) := by
        rw [hs, map_mul]
      _ = g (algebraMap A B r) := congrArg g hz
      _ = f (algebraMap A B r) := by simp [f, g]
      _ = f z * f (algebraMap A B s) := by rw [← hz, map_mul]
  refine ⟨IsLocalization.flat B S, ?_⟩
  algebraize [Algebra.TensorProduct.lmul' A (S := B) |>.toRingHom]
  apply RingHom.Flat.of_bijective
  constructor
  · exact h_epi.injective_lift_mul
  · intro b
    refine ⟨1 ⊗ₜ[A] b, ?_⟩
    simp

end Algebra.CotangentComplex
