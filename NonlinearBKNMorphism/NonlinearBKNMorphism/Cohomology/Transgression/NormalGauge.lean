import NonlinearBKNMorphism.Geometry.Correspondence.FiberIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section

open MeasureTheory Filter Topology

namespace NonlinearBKNMorphism.Transgression

/-!
# Normal gauge from a time-dependent immersion in Darboux coordinates

The spatial coordinate is centered at zero. If the time derivative of j
has a tangential part, take its inverse image w under the spatial
differential and replace j(t,y) by j(t,y−t w(y)). Only the first jet
of the change of parameters is needed. Mixed partials of the new
immersion are obtained from the symmetry of its actual second derivative.
-/

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {k : ℕ}

def tangentialSpeed (j : ℝ × V → E) (F : V → Submodule ℂ E)
    (L : V → E →L[ℝ] V) (y : V) : V :=
  L y ((F y).starProjection (fderiv ℝ j (0,y) (1,0)))

/-- In these coordinates F is the vertical tangent image along the
initial immersion. The inverse L is only used on that image. -/
structure ImmersionChart (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (k : ℕ) where
  j : ℝ × V → E
  F : V → Submodule ℂ E
  L : V → E →L[ℝ] V
  frame : Module.Basis (Fin (2*k)) ℝ V
  smooth : ContDiffAt ℝ 2 j 0
  tangential : ∀ᶠ y in 𝓝 (0 : V), ∀ u : V, fderiv ℝ j (0,y) (0,u) ∈ F y
  inverse : ∀ᶠ y in 𝓝 (0 : V), ∀ v ∈ F y, fderiv ℝ j (0,y) (0,L y v) = v
  regular : ContDiffAt ℝ 2 (tangentialSpeed j F L) 0

namespace ImmersionChart

variable (D : ImmersionChart V E k)

def w : V → V := tangentialSpeed D.j D.F D.L

def gauge (p : ℝ × V) : ℝ × V := (p.1, p.2 - p.1 • D.w p.2)

def corrected : ℝ × V → E := D.j ∘ D.gauge

theorem initial (y : V) : D.gauge (0,y) = (0,y) := by simp [gauge]

theorem corrected_smooth : ContDiffAt ℝ 2 D.corrected 0 := by
  have hg : ContDiffAt ℝ 2 D.gauge 0 := by
    exact contDiffAt_fst.prodMk (contDiffAt_snd.sub (contDiffAt_fst.smul
      (D.regular.comp 0 contDiffAt_snd)))
  have h : ContDiffAt ℝ 2 D.j (D.gauge 0) := by
    simpa only [show D.gauge 0 = 0 from D.initial 0] using D.smooth
  exact h.comp 0 hg

theorem gauge_derivative {y : V} (hw : DifferentiableAt ℝ D.w y) (u : ℝ × V) :
    fderiv ℝ D.gauge (0,y) u = (u.1, u.2 - u.1 • D.w y) := by
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := ((0,y) : ℝ × V))
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := ((0,y) : ℝ × V))
  have hw' : HasFDerivAt D.w (fderiv ℝ D.w y) (Prod.snd ((0,y) : ℝ × V)) := hw.hasFDerivAt
  have h := ht.prodMk (hs.sub (ht.smul (hw'.comp (0,y) hs)))
  change HasFDerivAt D.gauge _ (0,y) at h
  rw [h.fderiv]
  simp

theorem corrected_derivative :
    ∀ᶠ y in 𝓝 (0 : V), ∀ u : ℝ × V,
      fderiv ℝ D.corrected (0,y) u =
        fderiv ℝ D.j (0,y) (u.1, u.2 - u.1 • D.w y) := by
  have hj : ∀ᶠ y in 𝓝 (0 : V), ContDiffAt ℝ 2 D.j (0,y) := by
    have t : Tendsto (fun y : V => ((0,y) : ℝ × V)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact t.eventually (D.smooth.eventually (by norm_num))
  filter_upwards [hj, D.regular.eventually (by norm_num)] with y hy hw u
  have hw' : DifferentiableAt ℝ D.w y := hw.differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ D.gauge (0,y) :=
    differentiableAt_fst.prodMk (differentiableAt_snd.sub
       (differentiableAt_fst.smul (hw'.comp (0,y) differentiableAt_snd)))
  have h : DifferentiableAt ℝ D.j (D.gauge (0,y)) := by
    rw [D.initial]
    exact hy.differentiableAt (by norm_num)
  rw [corrected, fderiv_comp _ h hg, ContinuousLinearMap.comp_apply, D.gauge_derivative hw',
    D.initial]

def speed (y : V) : E := (D.F y)ᗮ.starProjection (fderiv ℝ D.j (0,y) (1,0))

theorem normal_speed :
    ∀ᶠ y in 𝓝 (0 : V), fderiv ℝ D.corrected (0,y) (1,0) = D.speed y := by
  filter_upwards [D.corrected_derivative, D.inverse] with y hy hi
  rw [hy, speed, Submodule.starProjection_orthogonal]
  change fderiv ℝ D.j (0,y) (1, (0 : V) - (1 : ℝ) • D.w y) =
    fderiv ℝ D.j (0,y) (1,0) - (D.F y).starProjection (fderiv ℝ D.j (0,y) (1,0))
  rw [one_smul, show ((1, (0 : V) - D.w y) : ℝ × V) = (1,0) - (0,D.w y) by simp, map_sub]
  exact congrArg (fderiv ℝ D.j (0,y) (1,0) - ·) (hi _ ((D.F y).starProjection_apply_mem _))

theorem normality :
    ∀ᶠ y in 𝓝 (0 : V), ∀ u : V,
      symp (fderiv ℝ D.corrected (0,y) (1,0)) (fderiv ℝ D.corrected (0,y) (0,u)) = 0 := by
  filter_upwards [D.normal_speed, D.corrected_derivative, D.tangential] with y hs hj ht u
  rw [hs, hj, symp]
  have hm : D.speed y ∈ (D.F y)ᗮ := (D.F y)ᗮ.starProjection_apply_mem _
  have h := (Submodule.mem_orthogonal' _ _).mp hm _ (ht u)
  simpa using congrArg Complex.im h

/-- Differentiate the derivative of j′ along a real line. -/
theorem second_derivative (u v : ℝ × V) :
    HasDerivAt (fun t : ℝ => fderiv ℝ D.corrected (t • u) v)
      (fderiv ℝ (fderiv ℝ D.corrected) 0 u v) 0 := by
  have he : ContDiffAt ℝ 1 (fderiv ℝ D.corrected) 0 :=
    D.corrected_smooth.fderiv_right (by norm_num)
  have hl : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa using! (hasDerivAt_id' (0 : ℝ)).smul_const u
  have hd : DifferentiableAt ℝ (fderiv ℝ D.corrected) ((0 : ℝ) • u) := by
    rw [zero_smul]
    exact he.differentiableAt (by norm_num)
  have hb : HasDerivAt (fun t : ℝ => fderiv ℝ D.corrected (t • u))
      (fderiv ℝ (fderiv ℝ D.corrected) 0 u) 0 := by
    have hbb := hd.hasFDerivAt.comp_hasDerivAt 0 hl
    rw [zero_smul] at hbb
    exact hbb
  let ev : ((ℝ × V) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  exact ev.hasFDerivAt.comp_hasDerivAt 0 hb


/-- The normal jet used in the variation of the symplectic volume.
All functions in this jet are derivatives of the same two-variable map. -/
def jet : NormalJet E k where
  moving := fun i t => fderiv ℝ D.corrected (t • ((1,0) : ℝ × V)) (0,D.frame i)
  velocity := fun i t => fderiv ℝ D.corrected (t • ((0,D.frame i) : ℝ × V)) (1,0)
  tangent := fun i j t => fderiv ℝ D.corrected (t • ((0,D.frame i) : ℝ × V)) (0,D.frame j)
  dVelocity := fun i => fderiv ℝ (fderiv ℝ D.corrected) 0 (1,0) (0,D.frame i)
  second := fun i j => fderiv ℝ (fderiv ℝ D.corrected) 0 (0,D.frame i) (0,D.frame j)
  initial := by intros; simp
  same := by intros; simp
  time := fun i => D.second_derivative (1,0) (0,D.frame i)
  space := by
    intro i
    have h := D.corrected_smooth.isSymmSndFDerivAt (by simp)
    rw [h.eq (1,0) (0,D.frame i)]
    exact D.second_derivative (0,D.frame i) (1,0)
  spatial := fun i j => D.second_derivative _ _
  symmetric := fun i j => (D.corrected_smooth.isSymmSndFDerivAt (by simp)).eq _ _
  normal := by
    intro i j
    have hu : Tendsto (fun t : ℝ => t • D.frame i) (𝓝 0) (𝓝 0) := by
      have hh : Tendsto (fun t : ℝ => t • D.frame i) (𝓝 0) (𝓝 ((0 : ℝ) • D.frame i)) :=
        (continuous_id.smul (continuous_const (y := D.frame i))).continuousAt
      rw [zero_smul] at hh
      exact hh
    filter_upwards [hu.eventually D.normality] with t ht
    convert ht (D.frame j) using 1
    simp [Prod.smul_mk]

theorem initial_speed (i : Fin (2*k)) : D.jet.velocity i 0 = D.speed 0 := by
  change fderiv ℝ D.corrected ((0 : ℝ) • ((0,D.frame i) : ℝ × V)) (1,0) = D.speed 0
  rw [zero_smul]
  exact D.normal_speed.self_of_nhds

theorem path_speed : HasDerivAt (fun t : ℝ => D.corrected (t,0)) (D.speed 0) 0 := by
  have h : HasDerivAt (fun t : ℝ => (t,(0 : V))) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have d : DifferentiableAt ℝ D.corrected ((0,0) : ℝ × V) :=
    D.corrected_smooth.differentiableAt (by norm_num)
  have p := d.hasFDerivAt.comp_hasDerivAt 0 h
  rw [D.normal_speed.self_of_nhds] at p
  exact p

end ImmersionChart


/-! ## From moving immersions and Hamiltonians to the fiber integral -/

variable {Y : Type*} {A K : Y → E} {m : Y → ℝ}

/-- The ambient Hamiltonian is pulled back by symplectic transport
before taking the time derivative. The identities prescribe its
horizontal and vertical partial derivatives independently. -/
structure Transported (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) (A K : Y → E) (m : Y → ℝ) where
  chart : Y → ImmersionChart V E k
  nondegenerate : ∀ x, (chart x).jet.volume 0 ≠ 0
  ambient : Y → E
  normalSpeed : ∀ x, (chart x).speed 0 = A x
  normalField : ∀ x, ((chart x).F 0)ᗮ.starProjection (ambient x) = K x
  H : Y → ℝ × E → ℝ
  smooth : ∀ x, DifferentiableAt ℝ (H x) (0, (chart x).j (0,0))
  horizontal : ∀ x, fderiv ℝ (H x) (0, (chart x).j (0,0)) (1,0) = m x
  vertical : ∀ x v, fderiv ℝ (H x) (0, (chart x).j (0,0)) (0,v) = -symp (ambient x) v

/-- Tangential velocity is removed by the reparametrization. The
tangential part of the Hamiltonian field is removed by the actual
orthogonal projection in the same tangent image. -/
def Transported.variation (T : Transported V k A K m) : NormalVariation k A K m where
  jet := fun x => (T.chart x).jet
  regular := T.nondegenerate
  path := fun x t => (T.chart x).corrected (t,0)
  speed := fun x => T.normalSpeed x ▸ (T.chart x).path_speed
  agree := fun x i => ((T.chart x).initial_speed i).trans (T.normalSpeed x)
  tangent := fun x => ((T.chart x).F 0).starProjection (T.ambient x)
  orthogonal := by
    intro x
    rw [← T.normalSpeed x, symp]
    have ha : (T.chart x).speed 0 ∈ ((T.chart x).F 0)ᗮ :=
      ((T.chart x).F 0)ᗮ.starProjection_apply_mem _
    rw [(Submodule.mem_orthogonal' _ _).mp ha _ (((T.chart x).F 0).starProjection_apply_mem _)]
    rfl
  potential := T.H
  differential := fun x => fderiv ℝ (T.H x) (0, (T.chart x).j (0,0))
  differentiable := by
    intro x
    rw [ImmersionChart.corrected, Function.comp_apply, ImmersionChart.initial]
    exact (T.smooth x).hasFDerivAt
  horizontal := T.horizontal
  hamiltonian := by
    intro x v
    rw [T.vertical, ← T.normalField x, Submodule.starProjection_orthogonal,
      sub_apply, ContinuousLinearMap.id_apply, sub_add_cancel]

variable [MeasurableSpace Y] {ν : Measure Y} {c : Y → Components E}

/-- Construct the input of Theorem 5.35 in a commuting coordinate
pair. The horizontal derivative m is shared, as required by the
vanishing of the appropriate curvature component. The domination and
integrability hypotheses are on actual chart integrands. -/
def VariationPair.ofTransported
    (P : Transported V k (fun x => realA (c x)) (fun x => imagK (c x)) m)
    (Q : Transported V k (fun x => imagA (c x)) (fun x => realK (c x)) m)
    (hp : Controlled ν P.variation.integrand) (hq : Controlled ν Q.variation.integrand)
    (hu : Integrable (fun x => symp (realA (c x)) (imagK (c x))) ν)
    (hv : Integrable (fun x => symp (imagA (c x)) (realK (c x))) ν)
    (hm : Integrable m ν)
    (hc : Integrable (fun x => (c x).conjugateEnergy) ν)
    (hd : Integrable (fun x => (c x).energy) ν) :
    VariationPair k ν c :=
  ⟨m, P.variation, Q.variation, hp, hq, hu, hv, hm, hc, hd⟩

end NonlinearBKNMorphism.Transgression
