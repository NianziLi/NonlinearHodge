import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rotation of the second homogeneous coordinate

The ruled surface has two distinguished sections. The path from the identity
to the sign involution fixes both sections. In the two split charts it acts
by opposite phases, which commute with all the marking translations.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

open Set Filter Topology Complex Examples DegreeChange
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable (u : ℂ)

local notation "J" => 𝓘(ℂ,Coord 2)
local notation "R" => 𝓘(ℝ,Coord 2)

def phase (s : ℝ) : ℂ := exp (I * Real.pi * s)

theorem phase_ne (s : ℝ) : phase s ≠ 0 := exp_ne_zero _

theorem phase_norm (s : ℝ) : ‖phase s‖ = 1 := by simp [phase,norm_exp]

theorem phase_neg (s : ℝ) : phase (-s) = (phase s)⁻¹ := by
  rw [phase,ofReal_neg,mul_neg,exp_neg]
  rfl

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  rw [phase,ofReal_add,mul_add,exp_add]
  rfl

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_one : phase 1 = -1 := by
  rw [phase,ofReal_one,mul_one,mul_comm I,exp_pi_mul_I]

private def rotate (s : ℝ) (x : Twisted u) : Twisted u :=
  ((product u x).1, OnePoint.map (fun w : ℂ => (phase s)⁻¹ * w) (product u x).2)

private theorem rotate_homogeneous (s : ℝ) (z a b : ℂ) :
    rotate u s (raw u z a b) = raw u z a (phase s * b) := by
  apply (product u).injective
  change ((product u (raw u z a b)).1,
    OnePoint.map (fun w : ℂ => (phase s)⁻¹ * w) (product u (raw u z a b)).2) = _
  by_cases hb : b = 0
  · rw [hb,mul_zero,raw_zero]
    rfl
  rw [raw_finite u _ _ _ hb,raw_finite u _ _ _ (mul_ne_zero (phase_ne s) hb)]
  change (Square.π z, ↑((phase s)⁻¹ * (ρ u z * (a / b)))) =
    (Square.π z, (↑(ρ u z * (a / (phase s * b))) : Sphere))
  simp only [div_eq_mul_inv,mul_inv]
  congr 2
  ring

private theorem rotate_add_aux (s t : ℝ) (x : Twisted u) :
    rotate u s (rotate u t x) = rotate u (s+t) x := by
  obtain ⟨z,a,b,_,rfl⟩ := cover u x
  rw [rotate_homogeneous,rotate_homogeneous,rotate_homogeneous,phase_add,mul_assoc]

private theorem rotate_zero_aux (x : Twisted u) : rotate u 0 x = x := by
  obtain ⟨z,a,b,_,rfl⟩ := cover u x
  rw [rotate_homogeneous,phase_zero,one_mul]

/-- The coordinate multipliers in the charts at infinity and at zero. -/
def multiplier (i : Bool) (s : ℝ) := if i then phase s else phase (-s)

theorem multiplier_norm (i : Bool) (s : ℝ) : ‖multiplier i s‖ = 1 := by
  cases i <;> simp [multiplier,phase_norm]

def spin (i : Bool) (s : ℝ) (x : Coord 2) : Coord 2 :=
  ![x 0,multiplier i s * x 1]

private theorem rotate_local (i : Bool) (s : ℝ) (x : Coord 2) :
    rotate u s (param u i x) = param u i (spin i s x) := by
  rw [param_raw,param_raw]
  cases i <;> simp only [Bool.false_eq_true,↓reduceIte,rotate_homogeneous]
  · change raw u (x 0) (x 1) (phase s * 1) =
      raw u (x 0) (phase (-s) * x 1) 1
    rw [phase_neg,← scale u (x 0) ((phase s)⁻¹ * x 1) 1 (phase s) (phase_ne s),
      mul_inv_cancel_left₀ (phase_ne s)]
  · rfl

private theorem rotate_hol (s : ℝ) : ContMDiff J J ∞ (rotate u s) := by
  intro x
  obtain ⟨⟨i,a⟩,h⟩ := chart_cover u x
  have hs : ContDiff ℂ ∞ (spin i s) := by
    apply contDiff_pi.mpr
    intro k
    fin_cases k
    · exact contDiff_pi.mp contDiff_id (0 : Fin 2)
    · exact contDiff_const.mul (contDiff_pi.mp contDiff_id (1 : Fin 2))
  have hc := (contMDiff_iff_contDiff.mpr hs _).comp x (chart_smooth u i a h)
  apply ((param_smooth u i _).comp x hc).congr_of_eventuallyEq
  filter_upwards [(chart u i a).open_source.eventually_mem h] with y hy
  change rotate u s y = param u i (spin i s (chart u i a y))
  rw [← rotate_local,← chart_symm u i a,(chart u i a).left_inv hy]

def rotation (s : ℝ) : Bihol 2 (Twisted u) where
  e := {
    toFun := rotate u s
    invFun := rotate u (-s)
    left_inv := fun x => by rw [rotate_add_aux,neg_add_cancel,rotate_zero_aux]
    right_inv := fun x => by rw [rotate_add_aux,add_neg_cancel,rotate_zero_aux]
    continuous_toFun := (rotate_hol u s).continuous
    continuous_invFun := (rotate_hol u (-s)).continuous }
  hol := (rotate_hol u s).mdifferentiable (by simp)
  invHol := (rotate_hol u (-s)).mdifferentiable (by simp)

theorem rotate_raw (s : ℝ) (z a b : ℂ) :
    (rotation u s).e (raw u z a b) = raw u z a (exp (I * Real.pi * s) * b) :=
  rotate_homogeneous u s z a b

theorem rotate_param (s : ℝ) (i : Bool) (x : Coord 2) :
    (rotation u s).e (param u i x) = param u i (spin i s x) :=
  rotate_local u i s x

theorem rotate_zero (x : Twisted u) : (rotation u 0).e x = x := rotate_zero_aux u x

theorem rotate_one (z a b : ℂ) :
    (rotation u 1).e (raw u z a b) = raw u z a (-b) := by
  rw [rotate_raw,← phase,phase_one,neg_one_mul]

theorem rotate_add (s t : ℝ) (x : Twisted u) :
    (rotation u s).e ((rotation u t).e x) = (rotation u (s+t)).e x :=
  rotate_add_aux u s t x

theorem rotate_involutive : Function.Involutive (rotation u 1).e := by
  intro x
  obtain ⟨z,a,b,_,rfl⟩ := cover u x
  rw [rotate_one,rotate_one,neg_neg]

theorem rotate_infty (s : ℝ) (z a : ℂ) :
    (rotation u s).e (raw u z a 0) = raw u z a 0 := by
  rw [rotate_raw,mul_zero]

theorem rotate_origin (s : ℝ) (z b : ℂ) :
    (rotation u s).e (raw u z 0 b) = raw u z 0 b := by
  rw [rotate_raw]
  simpa only [phase,mul_zero] using scale u z 0 b (phase s) (phase_ne s)

private theorem spin_smooth (i : Bool) :
    ContDiff ℝ ∞ (fun p : ℝ × Coord 2 => spin i p.1 p.2) := by
  have hm : ContDiff ℝ ∞ (multiplier i) := by
    have hr : ContDiff ℝ ∞ (fun s : ℝ => (s:ℂ)) := Complex.ofRealCLM.contDiff
    have hφ : ContDiff ℝ ∞ phase :=
      (contDiff_const.mul hr : ContDiff ℝ ∞ (fun s : ℝ => I * Real.pi * (s:ℂ))).cexp
    cases i
    · exact hφ.comp contDiff_id.neg
    · exact hφ
  have hh : ∀ k : Fin 2, ContDiff ℝ ∞ (fun x : ℝ × Coord 2 => x.2 k) :=
    contDiff_pi.mp contDiff_snd
  apply contDiff_pi.mpr
  intro k
  fin_cases k
  · exact hh 0
  · exact (hm.comp contDiff_fst).mul (hh 1)

/-- The joint smoothness includes the real parameter across both fixed sections. -/
theorem rotate_smooth :
    ContMDiff (𝓘(ℝ,ℝ).prod R) R ∞ (fun p : ℝ × Twisted u => (rotation u p.1).e p.2) := by
  intro p
  obtain ⟨⟨i,a⟩,h⟩ := chart_cover u p.2
  have hc : ContMDiffAt R R ∞ (chart u i a) p.2 := by
    obtain ⟨h₁,h₂⟩ := contMDiffAt_iff.mp (chart_smooth u i a h)
    exact contMDiffAt_iff.mpr ⟨h₁,h₂.restrict_scalars ℝ⟩
  have hp : ContMDiff R R ∞ (param u i) := by
    intro x
    obtain ⟨h₁,h₂⟩ := contMDiffAt_iff.mp (param_smooth u i x)
    exact contMDiffAt_iff.mpr ⟨h₁,h₂.restrict_scalars ℝ⟩
  have hf : ContMDiffAt (𝓘(ℝ,ℝ).prod R) 𝓘(ℝ,ℝ) ∞ Prod.fst p := contMDiffAt_fst
  have hr : ContMDiffAt (𝓘(ℝ,ℝ).prod R) R ∞ Prod.snd p := contMDiffAt_snd
  have hd := hf.prodMk_space (hc.comp p hr)
  have hm := (contMDiff_iff_contDiff.mpr (spin_smooth i) _).comp p hd
  apply ((hp _).comp p hm).congr_of_eventuallyEq
  filter_upwards [hr.continuousAt.eventually ((chart u i a).open_source.eventually_mem h)]
    with q hq
  change (rotation u q.1).e q.2 = param u i (spin i q.1 (chart u i a q.2))
  rw [← rotate_param,← chart_symm u i a,(chart u i a).left_inv hq]

/-- Every time slice belongs to the identity component for the compact-open topology. -/
theorem rotate_autZero (s : ℝ) : AutZero (rotation u s) := by
  let g : ℝ → C(Twisted u,Twisted u) := fun t => asMap (rotation u t)
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g (rotate_smooth u).continuous
  refine ⟨Set.range g,isPreconnected_range hg,?_,⟨0,?_⟩,⟨s,rfl⟩⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨rotation u t,rfl⟩
  · exact ContinuousMap.ext (rotate_zero u)

end NonlinearBKNMorphism.Polarized.Jumping.Twisted
