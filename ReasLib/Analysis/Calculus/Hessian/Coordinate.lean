/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Coordinate Hessians and second derivatives along lines

The Hessian matrix of a real function on `Fin n → ℝ` is defined by
iterating the coordinate derivatives. For a function that is twice
continuously differentiable on an open set, its entries are evaluations
of the second Fréchet derivative on pairs of coordinate vectors, and the
matrix is symmetric. The second derivative along a line through a point
of the set is the Hessian quadratic form evaluated on the line direction.
-/

@[expose] public section

open scoped Matrix Topology

/-- Restricting a `C^2` function to a line is `C^2` on any interval contained in `C`. -/
lemma contDiffOn_line_restrict {n : Nat} {C : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hcont : ContDiffOn ℝ 2 f C) {y z : Fin n → ℝ} {a b : ℝ}
    (hmem : ∀ t ∈ Set.Ioo a b, y + t • z ∈ C) :
    ContDiffOn ℝ 2 (fun t : ℝ => f (y + t • z)) (Set.Ioo a b) := by
  have hid : ContDiffOn ℝ 2 (fun t : ℝ => t) (Set.Ioo a b) := by
    simpa using! (contDiffOn_id : ContDiffOn ℝ 2 (id : ℝ → ℝ) (Set.Ioo a b))
  have hconsty : ContDiffOn ℝ 2 (fun _ : ℝ => y) (Set.Ioo a b) := contDiffOn_const
  have hconstz : ContDiffOn ℝ 2 (fun _ : ℝ => z) (Set.Ioo a b) := contDiffOn_const
  have hsmul : ContDiffOn ℝ 2 (fun t : ℝ => t • z) (Set.Ioo a b) := hid.smul hconstz
  have hline : ContDiffOn ℝ 2 (fun t : ℝ => y + t • z) (Set.Ioo a b) := hconsty.add hsmul
  have hmaps : Set.MapsTo (fun t : ℝ => y + t • z) (Set.Ioo a b) C := by
    intro t ht
    exact hmem t ht
  simpa [Function.comp] using! hcont.comp hline hmaps

/-- An open set contains a small open interval of a line through any point. -/
lemma exists_line_interval_subset {n : Nat} {C : Set (Fin n → ℝ)} (hopen : IsOpen C)
    {x : Fin n → ℝ} (hx : x ∈ C) (z : Fin n → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε, x + t • z ∈ C := by
  have hcont : Continuous fun t : ℝ => x + t • z := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const))
  have hopen_pre : IsOpen ((fun t : ℝ => x + t • z) ⁻¹' C) := hopen.preimage hcont
  have hmem : (0 : ℝ) ∈ (fun t : ℝ => x + t • z) ⁻¹' C := by
    simpa using hx
  have hnhds : (fun t : ℝ => x + t • z) ⁻¹' C ∈ 𝓝 (0 : ℝ) :=
    hopen_pre.mem_nhds hmem
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, εpos, hball⟩
  refine ⟨ε, εpos, ?_⟩
  intro t ht
  have ht' : t ∈ Metric.ball (0 : ℝ) ε := by
    simpa [Real.ball_eq_Ioo] using ht
  exact hball ht'

/-- The Hessian matrix defined by iterated coordinate derivatives. -/
noncomputable def hessianMatrix {n : Nat} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    deriv (fun t : ℝ => deriv (fun s : ℝ =>
      f (x + s • (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)) +
        t • (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)))) 0) 0

/-- Derivative along a line equals the Fréchet derivative applied to the direction. -/
lemma line_deriv_eq_fderiv {n : Nat} {f : (Fin n → ℝ) → ℝ} {y z : Fin n → ℝ} {t : ℝ}
    (hderiv : DifferentiableAt ℝ f (y + t • z)) :
    deriv (fun s : ℝ => f (y + s • z)) t = (fderiv ℝ f (y + t • z)) z := by
  have hline : HasFDerivAt (fun s : ℝ => y + s • z)
      ((1 : ℝ →L[ℝ] ℝ).smulRight z) t := by
    have hsmul : HasFDerivAt (fun s : ℝ => s • z) ((1 : ℝ →L[ℝ] ℝ).smulRight z) t := by
      simpa using ((1 : ℝ →L[ℝ] ℝ).smulRight z).hasFDerivAt
    simpa using hsmul.const_add y
  have hcomp :
      HasFDerivAt (fun s : ℝ => f (y + s • z))
        ((fderiv ℝ f (y + t • z)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight z)) t :=
    (hderiv.hasFDerivAt.comp t hline)
  have hderiv' :
      HasDerivAt (fun s : ℝ => f (y + s • z))
        (((fderiv ℝ f (y + t • z)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight z)) 1) t :=
    hcomp.hasDerivAt
  have hderiv'' := hderiv'.deriv
  simpa using hderiv''

/-- Coordinate second derivatives match the second Fréchet derivative on basis vectors. -/
lemma hessian_entry_eq_fderiv {n : Nat} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hcont : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    hessianMatrix f x i j =
      (fderiv ℝ (fderiv ℝ f) x)
        (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))
        (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) := by
  classical
  let ei : Fin n → ℝ := Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)
  let ej : Fin n → ℝ := Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)
  let g : ℝ → ℝ := fun t => deriv (fun s : ℝ => f (x + s • ei + t • ej)) 0
  let h : ℝ → ℝ := fun t => (fderiv ℝ f (x + t • ej)) ei
  rcases (hcont.contDiffOn' (m := (2 : ℕ)) (hm := le_rfl) (h' := by simp)) with
    ⟨u, hu_open, hx_u, hcont_u⟩
  have hcont_u' : ContDiffOn ℝ 2 f u := by
    simpa using hcont_u
  have hmem : {t : ℝ | x + t • ej ∈ u} ∈ 𝓝 (0 : ℝ) := by
    have hcont_line : Continuous fun t : ℝ => x + t • ej := by
      simpa using! (continuous_const.add (continuous_id.smul continuous_const))
    have hopen_pre : IsOpen ((fun t : ℝ => x + t • ej) ⁻¹' u) :=
      hu_open.preimage hcont_line
    have h0 : (0 : ℝ) ∈ (fun t : ℝ => x + t • ej) ⁻¹' u := by
      simpa using hx_u
    exact hopen_pre.mem_nhds h0
  have hEq : g =ᶠ[𝓝 (0 : ℝ)] h := by
    refine Filter.mem_of_superset hmem ?_
    intro t ht
    have hcont_t : ContDiffAt ℝ 2 f (x + t • ej) :=
      hcont_u'.contDiffAt (hu_open.mem_nhds ht)
    have hdiff_t : DifferentiableAt ℝ f (x + t • ej) :=
      hcont_t.differentiableAt (by decide)
    have hline :=
      line_deriv_eq_fderiv (y := x + t • ej) (z := ei) (t := 0) (by simpa using hdiff_t)
    simpa [g, h, add_comm, add_left_comm, add_assoc] using hline
  have hderiv_eq : deriv g 0 = deriv h 0 := (Filter.EventuallyEq.deriv_eq hEq)
  have hcont_fderiv : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hcont.fderiv_right (m := 1) (hmn := by decide)
  have hdiff_fderiv : DifferentiableAt ℝ (fderiv ℝ f) x :=
    hcont_fderiv.differentiableAt (by decide)
  have hdiff_const : DifferentiableAt ℝ (fun _ : Fin n → ℝ => ei) x := by
    simp
  have hdiff_apply : DifferentiableAt ℝ (fun y : Fin n → ℝ => (fderiv ℝ f y) ei) x :=
    hdiff_fderiv.clm_apply hdiff_const
  have hderiv_h' :
      deriv h 0 = (fderiv ℝ (fun y : Fin n → ℝ => (fderiv ℝ f y) ei) x) ej := by
    simpa [h] using
      (line_deriv_eq_fderiv (y := x) (z := ej) (t := 0)
        (hderiv := by simpa using hdiff_apply))
  have hcalc :
      fderiv ℝ (fun y : Fin n → ℝ => (fderiv ℝ f y) ei) x =
        (fderiv ℝ f x).comp (fderiv ℝ (fun _ : Fin n → ℝ => ei) x) +
          (fderiv ℝ (fderiv ℝ f) x).flip ei := by
    simpa using
      (fderiv_clm_apply (c := fderiv ℝ f) (u := fun _ : Fin n → ℝ => ei)
        (hc := hdiff_fderiv) (hu := hdiff_const))
  have hderiv_h :
      deriv h 0 = (fderiv ℝ (fderiv ℝ f) x) ej ei := by
    calc
      deriv h 0 =
          (fderiv ℝ (fun y : Fin n → ℝ => (fderiv ℝ f y) ei) x) ej := hderiv_h'
      _ =
          ((fderiv ℝ f x).comp (fderiv ℝ (fun _ : Fin n → ℝ => ei) x) +
            (fderiv ℝ (fderiv ℝ f) x).flip ei) ej := by
              simp [hcalc]
      _ = (fderiv ℝ (fderiv ℝ f) x) ej ei := by
            simp [ContinuousLinearMap.flip_apply, fderiv_const_apply]
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    hcont.isSymmSndFDerivAt (hn := by simp)
  have hfinal :
      hessianMatrix f x i j = (fderiv ℝ (fderiv ℝ f) x) ei ej := by
    calc
      hessianMatrix f x i j = deriv g 0 := by
        simp [hessianMatrix, g, ei, ej, add_comm, add_left_comm]
      _ = deriv h 0 := hderiv_eq
      _ = (fderiv ℝ (fderiv ℝ f) x) ej ei := hderiv_h
      _ = (fderiv ℝ (fderiv ℝ f) x) ei ej := by
        simpa using hsymm ej ei
  simpa [ei, ej] using hfinal

/-- Second derivatives along lines are given by the Hessian quadratic form. -/
lemma line_second_deriv_eq_quadratic_form {n : Nat} {C : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hopen : IsOpen C) (hcont : ContDiffOn ℝ 2 f C)
    {y z : Fin n → ℝ} {t : ℝ} (ht : y + t • z ∈ C) :
    deriv (deriv (fun s : ℝ => f (y + s • z))) t =
      star z ⬝ᵥ (hessianMatrix f (y + t • z) *ᵥ z) := by
  classical
  have hcontx : ContDiffAt ℝ 2 f (y + t • z) := hcont.contDiffAt (hopen.mem_nhds ht)
  let g : ℝ → ℝ := fun s => deriv (fun r : ℝ => f (y + r • z)) s
  let h : ℝ → ℝ := fun s => (fderiv ℝ f (y + s • z)) z
  have hmem : {s : ℝ | y + s • z ∈ C} ∈ 𝓝 t := by
    have hcont_line : Continuous fun s : ℝ => y + s • z := by
      simpa using! (continuous_const.add (continuous_id.smul continuous_const))
    have hopen_pre : IsOpen ((fun s : ℝ => y + s • z) ⁻¹' C) := hopen.preimage hcont_line
    have ht' : t ∈ (fun s : ℝ => y + s • z) ⁻¹' C := by
      simpa using ht
    exact hopen_pre.mem_nhds ht'
  have hEq : g =ᶠ[𝓝 t] h := by
    refine Filter.mem_of_superset hmem ?_
    intro s hs
    have hcont_s : ContDiffAt ℝ 2 f (y + s • z) := hcont.contDiffAt (hopen.mem_nhds hs)
    have hdiff_s : DifferentiableAt ℝ f (y + s • z) :=
      hcont_s.differentiableAt (by decide)
    simpa [g, h] using (line_deriv_eq_fderiv (y := y) (z := z) (t := s) hdiff_s)
  have hderiv_eq : deriv g t = deriv h t := (Filter.EventuallyEq.deriv_eq hEq)
  have hcont_fderiv : ContDiffAt ℝ 1 (fderiv ℝ f) (y + t • z) :=
    hcontx.fderiv_right (m := 1) (hmn := by decide)
  have hdiff_fderiv : DifferentiableAt ℝ (fderiv ℝ f) (y + t • z) :=
    hcont_fderiv.differentiableAt (by decide)
  have hdiff_const : DifferentiableAt ℝ (fun _ : Fin n → ℝ => z) (y + t • z) := by
    simp
  have hdiff_apply :
      DifferentiableAt ℝ (fun x : Fin n → ℝ => (fderiv ℝ f x) z) (y + t • z) :=
    hdiff_fderiv.clm_apply hdiff_const
  have hderiv_h' :
      deriv h t = (fderiv ℝ (fun x : Fin n → ℝ => (fderiv ℝ f x) z) (y + t • z)) z := by
    simpa [h] using
      (line_deriv_eq_fderiv (y := y) (z := z) (t := t) (hderiv := hdiff_apply))
  have hcalc :
      fderiv ℝ (fun x : Fin n → ℝ => (fderiv ℝ f x) z) (y + t • z) =
        (fderiv ℝ f (y + t • z)).comp (fderiv ℝ (fun _ : Fin n → ℝ => z) (y + t • z)) +
          (fderiv ℝ (fderiv ℝ f) (y + t • z)).flip z := by
    simpa using
      (fderiv_clm_apply (c := fderiv ℝ f) (u := fun _ : Fin n → ℝ => z)
        (hc := hdiff_fderiv) (hu := hdiff_const))
  have hderiv_h :
      deriv h t = (fderiv ℝ (fderiv ℝ f) (y + t • z)) z z := by
    calc
      deriv h t =
          (fderiv ℝ (fun x : Fin n → ℝ => (fderiv ℝ f x) z) (y + t • z)) z := hderiv_h'
      _ =
          ((fderiv ℝ f (y + t • z)).comp (fderiv ℝ (fun _ : Fin n → ℝ => z) (y + t • z)) +
            (fderiv ℝ (fderiv ℝ f) (y + t • z)).flip z) z := by
              simp [hcalc]
      _ = (fderiv ℝ (fderiv ℝ f) (y + t • z)) z z := by
            simp [ContinuousLinearMap.flip_apply, fderiv_const_apply]
  have hderiv_line :
      deriv (deriv (fun s : ℝ => f (y + s • z))) t =
        (fderiv ℝ (fderiv ℝ f) (y + t • z)) z z := by
    calc
      deriv (deriv (fun s : ℝ => f (y + s • z))) t = deriv g t := by
        rfl
      _ = deriv h t := hderiv_eq
      _ = (fderiv ℝ (fderiv ℝ f) (y + t • z)) z z := hderiv_h
  let B := fderiv ℝ (fderiv ℝ f) (y + t • z)
  have hentry :
      ∀ i j,
        B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))
          (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) =
          hessianMatrix f (y + t • z) i j := by
    intro i j
    simpa [B] using
      (hessian_entry_eq_fderiv (hcont := hcontx) i j).symm
  have hz : z = ∑ i, Pi.single (M := fun _ : Fin n => ℝ) i (z i) := by
    simpa using (Finset.univ_sum_single z).symm
  have hsingle :
      ∀ i, Pi.single (M := fun _ : Fin n => ℝ) i (z i) =
        z i • Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ) := by
    intro i
    ext j
    by_cases hji : j = i
    · subst hji
      simp [Pi.single]
    · simp [Pi.single, hji]
  have hsum1 :
      B z = ∑ i, z i • B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)) := by
    have hsum :=
      map_sum (g := (B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →L[ℝ] ℝ))
        (f := fun i => Pi.single (M := fun _ : Fin n => ℝ) i (z i))
        (s := Finset.univ)
    have hsum' :
        B z = ∑ i, B (Pi.single (M := fun _ : Fin n => ℝ) i (z i)) := by
      have hsum' := hsum
      rw [← hz] at hsum'
      exact hsum'
    calc
      B z = ∑ i, B (Pi.single (M := fun _ : Fin n => ℝ) i (z i)) := hsum'
      _ = ∑ i, z i • B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            calc
              B (Pi.single (M := fun _ : Fin n => ℝ) i (z i)) =
                  B (z i • Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)) := by
                    simp [hsingle i]
              _ = z i • B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)) := by
                    simp [map_smul]
  have hsum1z :
      B z z = (∑ i, z i • B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))) z := by
    simpa using congrArg (fun g' => g' z) hsum1
  have hsum2 :
      (∑ i, z i • B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))) z =
        ∑ i, z i * B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)) z := by
    simp [smul_eq_mul]
  have hsum3 :
      ∀ i,
        B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)) z =
          ∑ j, z j *
            B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))
              (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) := by
    intro i
    have hsum :=
      map_sum
        (g := (B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)) :
          (Fin n → ℝ) →ₗ[ℝ] ℝ))
        (f := fun j => Pi.single (M := fun _ : Fin n => ℝ) j (z j))
        (s := Finset.univ)
    have hsum' :
        B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)) z =
          ∑ j, B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))
            (Pi.single (M := fun _ : Fin n => ℝ) j (z j)) := by
      have hsum' := hsum
      rw [← hz] at hsum'
      exact hsum'
    calc
      B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)) z =
          ∑ j, B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))
            (Pi.single (M := fun _ : Fin n => ℝ) j (z j)) := hsum'
      _ = ∑ j, z j *
            B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))
              (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            calc
              B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))
                  (Pi.single (M := fun _ : Fin n => ℝ) j (z j)) =
                    B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))
                      (z j • Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) := by
                        simp [hsingle j]
              _ = z j •
                    B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))
                      (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) := by
                    simp [map_smul]
              _ = z j *
                    B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))
                      (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) := by
                    simp [smul_eq_mul]
  have hsumB :
      B z z =
        ∑ i, ∑ j, z i *
          B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))
            (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) * z j := by
    calc
      B z z = (∑ i, z i • B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))) z := hsum1z
      _ = ∑ i, z i * B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)) z := hsum2
      _ = ∑ i, z i *
            (∑ j, z j *
              B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))
                (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ))) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [hsum3 i]
      _ = ∑ i, ∑ j, z i *
            B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))
              (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) * z j := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [Finset.mul_sum, mul_comm, mul_left_comm]
  have hquad' :
      star z ⬝ᵥ (hessianMatrix f (y + t • z) *ᵥ z) =
        ∑ i, ∑ j, z i * hessianMatrix f (y + t • z) i j * z j := by
    have hstar : (star z : Fin n → ℝ) = z := by
      ext i
      simp
    calc
      star z ⬝ᵥ (hessianMatrix f (y + t • z) *ᵥ z) =
          Matrix.toBilin' (hessianMatrix f (y + t • z)) z z := by
            simpa [hstar] using
              (Matrix.toBilin'_apply' (M := hessianMatrix f (y + t • z)) (v := z) (w := z)).symm
      _ = ∑ i, ∑ j, z i * hessianMatrix f (y + t • z) i j * z j := by
            simpa using
              (Matrix.toBilin'_apply (M := hessianMatrix f (y + t • z)) (x := z) (y := z))
  have hquad :
      B z z = star z ⬝ᵥ (hessianMatrix f (y + t • z) *ᵥ z) := by
    calc
      B z z =
          ∑ i, ∑ j, z i *
            B (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))
              (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)) * z j := hsumB
      _ = ∑ i, ∑ j, z i * hessianMatrix f (y + t • z) i j * z j := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp [hentry i j]
      _ = star z ⬝ᵥ (hessianMatrix f (y + t • z) *ᵥ z) := by
            simpa using hquad'.symm
  calc
    deriv (deriv (fun s : ℝ => f (y + s • z))) t =
        (fderiv ℝ (fderiv ℝ f) (y + t • z)) z z := hderiv_line
    _ = star z ⬝ᵥ (hessianMatrix f (y + t • z) *ᵥ z) := by
        simpa [B] using hquad

/-- The Hessian matrix is Hermitian at points of an open `C^2` set. -/
lemma hessian_symm {n : Nat} {C : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hopen : IsOpen C) (hcont : ContDiffOn ℝ 2 f C) {x : Fin n → ℝ} (hx : x ∈ C) :
    (hessianMatrix f x).IsHermitian := by
  classical
  have hcontx : ContDiffAt ℝ 2 f x := hcont.contDiffAt (hopen.mem_nhds hx)
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    hcontx.isSymmSndFDerivAt (hn := by simp)
  refine (Matrix.IsHermitian.ext_iff).2 ?_
  intro i j
  have hentry_ij := hessian_entry_eq_fderiv (hcont := hcontx) i j
  have hentry_ji := hessian_entry_eq_fderiv (hcont := hcontx) j i
  have hsymm' :=
    hsymm
      (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))
      (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ))
  simpa [hentry_ij, hentry_ji] using hsymm'.symm
