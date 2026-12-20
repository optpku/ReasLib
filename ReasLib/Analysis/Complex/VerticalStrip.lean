/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Uniform asymptotics at the ends of a vertical strip

The real part ranges over any fixed set and the imaginary part leaves
every compact set, without a choice of sign.
-/

@[expose] public section

open Filter Topology Asymptotics Set

namespace Complex

/-- Both signs of the imaginary part, with real part restricted to S. -/
def atImInfty (S : Set ℝ) : Filter ℂ :=
  comap im (cocompact ℝ) ⊓ 𝓟 (re ⁻¹' S)

theorem eventually_atImInfty {S : Set ℝ} {p : ℂ → Prop} :
    (∀ᶠ z in atImInfty S, p z) ↔
      ∀ᶠ y : ℝ in cocompact ℝ, ∀ x ∈ S, p (x + y * I) := by
  rw [atImInfty, eventually_inf_principal, eventually_comap]
  constructor
  · exact fun h ↦ h.mono fun y hy x hx ↦ hy _ (by simp) (by simpa using hx)
  · refine fun h ↦ h.mono fun y hy z hz hx ↦ ?_
    subst y
    simpa using hy z.re hx

theorem eventually_re_mem (S : Set ℝ) : ∀ᶠ z in atImInfty S, z.re ∈ S := by
  rw [atImInfty, eventually_inf_principal]
  exact Eventually.of_forall fun _ hz ↦ hz

theorem tendsto_im_atImInfty (S : Set ℝ) : Tendsto im (atImInfty S) (cocompact ℝ) :=
  tendsto_comap.mono_left inf_le_left

theorem tendsto_atImInfty_iff {ι : Type*} {l : Filter ι} {f : ι → ℂ} {S : Set ℝ} :
    Tendsto f l (atImInfty S) ↔
      (Tendsto (fun i ↦ |(f i).im|) l atTop ∧ ∀ᶠ i in l, (f i).re ∈ S) := by
  rw [atImInfty, tendsto_inf, tendsto_comap_iff, tendsto_principal,
    ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  rfl

theorem tendsto_abs_im_atImInfty (S : Set ℝ) :
    Tendsto (fun s : ℂ ↦ |s.im|) (atImInfty S) atTop :=
  (tendsto_atImInfty_iff.mp tendsto_id).1

theorem eventually_atImInfty_iff_exists {S : Set ℝ} {p : ℂ → Prop} :
    (∀ᶠ z in atImInfty S, p z) ↔ ∃ T : ℝ, ∀ z : ℂ, T ≤ |z.im| → z.re ∈ S → p z := by
  constructor
  · intro hp
    have hle : comap (fun z : ℂ ↦ |z.im|) atTop ⊓ 𝓟 (re ⁻¹' S) ≤ atImInfty S := by
      apply tendsto_id'.mp
      exact tendsto_atImInfty_iff.mpr
        ⟨tendsto_comap.mono_left inf_le_left, eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)⟩
    have hq := eventually_comap.mp (eventually_inf_principal.mp (hp.filter_mono hle))
    obtain ⟨T, hT⟩ := eventually_atTop.mp hq
    exact ⟨T, fun z hz ↦ hT _ hz z rfl⟩
  · rintro ⟨T, hT⟩
    filter_upwards [(tendsto_abs_im_atImInfty S).eventually (eventually_ge_atTop T),
      eventually_re_mem S] with z hz hs
    exact hT _ hz hs

theorem tendsto_vertical_atImInfty {S : Set ℝ} {x : ℝ} (hx : x ∈ S) :
    Tendsto (fun y : ℝ ↦ (x : ℂ) + y * I) (cocompact ℝ) (atImInfty S) := by
  intro p hp
  exact (eventually_atImInfty.mp (show ∀ᶠ z in atImInfty S, z ∈ p from hp)).mono
    fun _ hy ↦ hy x hx

/-- A fixed pole contributes a bounded term near both ends of any strip. -/
theorem isBigO_div_sub_atImInfty (A p : ℂ) (S : Set ℝ) :
    (fun s ↦ A / (s - p)) =O[atImInfty S] (fun _ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound ‖A‖ ?_
  have h := tendsto_norm_cocompact_atTop.comp (tendsto_im_atImInfty S)
  filter_upwards [h.eventually (eventually_ge_atTop (1 + ‖p.im‖))] with s hs
  have hb : 1 ≤ ‖s - p‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    rw [sub_im, ← Real.norm_eq_abs]
    exact le_trans (le_sub_iff_add_le.mpr hs) (norm_sub_norm_le _ _)
  rw [norm_div, norm_one, mul_one]
  exact div_le_self (norm_nonneg _) hb

theorem isBigO_one_atImInfty (S : Set ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (fun _ ↦ (1 : ℝ)) =O[atImInfty S] fun s ↦ (1 + ‖s.im‖) ^ r := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun s ↦ ?_)
  rw [one_mul, norm_one, Real.norm_of_nonneg (by positivity)]
  exact Real.one_le_rpow (by simp) hr

end Complex
