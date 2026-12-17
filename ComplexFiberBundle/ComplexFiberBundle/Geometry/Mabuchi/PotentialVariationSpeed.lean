import ComplexFiberBundle.Geometry.Mabuchi.MabuchiFiberIntegration
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
  {Ω : Forms n Y}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {W : Set X}
  {F : X → Forms n Y} {φ : X → Y → ℝ}

/-- The differential of a potential in a fixed local chart of the base.
No centering or equivariance conditions are imposed on this lift. -/
private def localRaw (φ : X → Y → ℝ) (x : X) : X →ₗ[ℝ] (Y → ℝ) :=
  LinearMap.pi (fun y => (fderiv ℝ (fun s => φ s y) x).toLinearMap)

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [ConnectedSpace Y] in
private lemma localRaw_joint (ho : IsOpen W)
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => φ u.1 (c.param u.2)) (W ×ˢ c.dom))
    (v : X) (c : Patch n Y) :
    ContDiffOn ℝ ∞ (fun u : X × Coord n => localRaw φ u.1 v (c.param u.2)) (W ×ˢ c.dom) := by
  let P : X × Coord n → ℝ := fun u => φ u.1 (c.param u.2)
  have hP : ContDiffOn ℝ ∞ P (W ×ˢ c.dom) := hp c
  intro p h
  have hn := (ho.prod c.openDom).mem_nhds h
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ P) p := (hP.contDiffAt hn).fderiv_right (by simp)
  apply ContDiffAt.contDiffWithinAt
  apply (hd.clm_apply (contDiffAt_const (c := (v,(0 : Coord n))))).congr_of_eventuallyEq
  filter_upwards [hn] with u hu
  have hh : HasFDerivAt (fun x : X => (x,u.2))
      ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] Coord n)) u.1 :=
    (ContinuousLinearMap.id ℝ X).hasFDerivAt.prodMk (hasFDerivAt_const _ _)
  have hg := (hP.contDiffAt ((ho.prod c.openDom).mem_nhds hu)).differentiableAt (by simp)
  exact DFunLike.congr_fun (hg.hasFDerivAt.comp u.1 hh).fderiv v

omit [ConnectedSpace Y] in
private lemma localRaw_smooth (ho : IsOpen W)
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => φ u.1 (c.param u.2)) (W ×ˢ c.dom))
    {x : X} (hx : x ∈ W) (v : X) :
    SmoothPotential (n := n) (localRaw φ x v) := by
  apply smoothFromPatches
  intro c z hz
  have h := (localRaw_joint ho hp v c).contDiffAt
    (prod_mem_nhds (ho.mem_nhds hx) (c.openDom.mem_nhds hz))
  have hi : ContDiffAt ℝ ∞ (fun y : Coord n => (x,y)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  exact h.comp z hi

private lemma localLine_deriv (x v : X) {f : X → ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) (0 : ℝ) := by
  let γ : ℝ → X := fun t => x + t • v
  have hγ : γ 0 = x := by simp [γ]
  have hd : HasDerivAt γ v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have h : HasFDerivAt f (fderiv ℝ f x) (γ 0) := hγ.symm ▸ hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 hd

omit [ConnectedSpace Y] in
private lemma localRaw_rate (ho : IsOpen W)
    (hf : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => F u.1 c u.2) (W ×ˢ c.dom))
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => φ u.1 (c.param u.2)) (W ×ˢ c.dom))
    (he : ∀ x ∈ W, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      F x c z a b = Ω c z a b + 2 * ddc (φ x) c z a b)
    {x : X} (hx : x ∈ W) (v : X) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom)
    (a b : Coord n) :
    fderiv ℝ (fun y => F y c z a b) x v = 2 * ddc (localRaw φ x v) c z a b := by
  let γ : ℝ → X := fun t => x + t • v
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have ht : γ ⁻¹' W ∈ 𝓝 (0:ℝ) :=
    hγ.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simpa [γ] using hx))
  have hS : SmoothAlong (n := n) (γ ⁻¹' W) (φ ∘ γ) := by
    intro e
    have hi : ContDiff ℝ ∞ (fun p : ℝ × Coord n => (γ p.1,p.2)) :=
      (hγ.comp contDiff_fst).prodMk contDiff_snd
    exact (hp e).comp hi.contDiffOn (fun _ h => ⟨h.1,h.2⟩)
  have hD : timePotential (φ ∘ γ) 0 = localRaw φ x v := by
    funext y
    obtain ⟨e,hy⟩ := patchCover (n := n) y
    obtain ⟨w,hw,rfl⟩ := hy
    have hi : ContDiffAt ℝ ∞ (fun u : X => (u,w)) x :=
      contDiffAt_id.prodMk contDiffAt_const
    have h := ((hp e).contDiffAt (prod_mem_nhds (ho.mem_nhds hx)
      (e.openDom.mem_nhds hw))).comp x hi
    exact (localLine_deriv x v (f := fun s => φ s (e.param w))
      (h.differentiableAt (by simp))).deriv
  have hF : DifferentiableAt ℝ (fun y => F y c z a b) x := by
    have hi : ContDiffAt ℝ ∞ (fun y : X => (y,z)) x :=
      contDiffAt_id.prodMk contDiffAt_const
    have h := ((hf c).contDiffAt (prod_mem_nhds (ho.mem_nhds hx)
      (c.openDom.mem_nhds hz))).comp x hi
    exact ((h.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hd := (hasDerivAt_realDDC hS ht c z hz a b).const_add (Ω c z a b)
  rw [hD] at hd
  apply (localLine_deriv x v hF).unique
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [ht] with t h
  exact he (γ t) h c z hz a b

private lemma local_mass_ne_zero (h : Kahler Ω) : (dV Ω).real univ ≠ 0 := by
  have hpos := volume_positive h isOpen_univ univ_nonempty
  rw [VolumeComparison.volumeOf_eq_dV h] at hpos
  let := dv_locallyFinite h
  exact (ENNReal.toReal_pos hpos.ne' (measure_ne_top (dV Ω) Set.univ)).ne'

private def localMean (F : X → Forms n Y) (φ : X → Y → ℝ) (x v : X) : ℝ :=
  ((dV (F x)).real univ)⁻¹ * (∫ y, localRaw φ x v y ∂dV (F x))

private def localCentered (F : X → Forms n Y) (φ : X → Y → ℝ) (x v : X) : Y → ℝ :=
  localRaw φ x v - fun _ => localMean F φ x v

omit [ConnectedSpace Y] in
private lemma centered_linear (ho : IsOpen W)
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => φ u.1 (c.param u.2)) (W ×ˢ c.dom))
    {x : X} (hx : x ∈ W) (hk : Kahler (F x)) :
    ∃ L : X →ₗ[ℝ] (Y → ℝ), ∀ v, L v = localCentered F φ x v := by
  have hi (v : X) := continuous_integrable hk (localRaw_smooth ho hp hx v).1
  refine ⟨⟨⟨localCentered F φ x,?_⟩,?_⟩,fun v => rfl⟩
  · intro a b
    funext y
    simp only [localCentered,localMean,map_add,Pi.add_apply,Pi.sub_apply,
      integral_add (hi a) (hi b)]
    ring
  · intro a b
    funext y
    simp only [localCentered,localMean,map_smul,Pi.smul_apply,Pi.sub_apply,
      RingHom.id_apply,smul_eq_mul,integral_const_mul]
    ring

private lemma centered_normal (ho : IsOpen W)
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => φ u.1 (c.param u.2)) (W ×ˢ c.dom))
    {x : X} (hx : x ∈ W) (hk : Kahler (F x)) (v : X) :
    NormalAt (F x) (localCentered F φ x v) := by
  have hu := localRaw_smooth ho hp hx v
  have hc : SmoothPotential (n := n) (fun _ : Y => localMean F φ x v) :=
    ⟨continuous_const,fun _ => contDiffOn_const⟩
  refine ⟨smoothSub hu hc,?_⟩
  change (∫ y, localRaw φ x v y - localMean F φ x v ∂dV (F x)) = 0
  rw [integral_sub (continuous_integrable hk hu.1) (continuous_integrable hk hc.1),
      integral_const,smul_eq_mul,localMean,← mul_assoc,
      mul_inv_cancel₀ (local_mass_ne_zero hk),one_mul,sub_self]

omit [ConnectedSpace Y] in
private lemma centered_rate (ho : IsOpen W)
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => φ u.1 (c.param u.2)) (W ×ˢ c.dom))
    {x : X} (hx : x ∈ W) (v : X) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom)
    (a b : Coord n) :
    2 * ddc (localRaw φ x v) c z a b = 2 * ddc (localCentered F φ x v) c z a b := by
  have hc : SmoothPotential (n := n) (fun _ : Y => localMean F φ x v) :=
    ⟨continuous_const,fun _ => contDiffOn_const⟩
  rw [localCentered,realDDC_sub (localRaw_smooth ho hp hx v) hc c z hz]
  simp [ddc, Function.comp_def]

private lemma localMean_smooth (ho : IsOpen W)
    (hk : ∀ x ∈ W, PotentialClass Ω (F x))
    (hf : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => F u.1 c u.2) (W ×ˢ c.dom))
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => φ u.1 (c.param u.2)) (W ×ˢ c.dom))
    (v : X) : ContDiffOn ℝ ∞ (fun x => localMean F φ x v) W := by
  have hF (x) (hx : x ∈ W) := (hk x hx).2.1
  let one : X → Y → ℝ := fun _ _ => 1
  have hc (c : Patch n Y) : ContDiffOn ℝ ∞
      (fun u : X × Coord n => one u.1 (c.param u.2)) (W ×ˢ c.dom) := contDiffOn_const
  have hm : ContDiffOn ℝ ∞ (fun x => (dV (F x)).real univ) W := by
    simpa only [one,potentialMetric,one_mul,integral_const,smul_eq_mul,mul_one] using
      family_pair_smooth (p := one) (q := one) ho hF hf hc hc
  have hn : ContDiffOn ℝ ∞ (fun x => ∫ y, localRaw φ x v y ∂dV (F x)) W := by
    simpa only [one,potentialMetric,mul_one] using
      family_pair_smooth (p := fun x => localRaw φ x v) (q := one) ho hF hf
        (localRaw_joint ho hp v) hc
  exact (hm.inv (fun x hx => local_mass_ne_zero (hF x hx))).mul hn

/-- Differentiate an arbitrary jointly smooth potential lift and subtract its
fiberwise average. This produces a linear normalized velocity one-form even
when the potential has been modified by a parameter-dependent constant. -/
theorem local_potential_speed (ho : IsOpen W)
    (hk : ∀ x ∈ W, PotentialClass Ω (F x))
    (hf : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => F u.1 c u.2) (W ×ˢ c.dom))
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => φ u.1 (c.param u.2)) (W ×ˢ c.dom))
    (he : ∀ x ∈ W, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      F x c z a b = Ω c z a b + 2 * ddc (φ x) c z a b) :
    ∃ D : X → X →ₗ[ℝ] (Y → ℝ),
      (∀ x ∈ W, ∀ v, NormalAt (F x) (D x v)) ∧
      (∀ v, ∀ c : Patch n Y, ContDiffOn ℝ ∞
        (fun u : X × Coord n => D u.1 v (c.param u.2)) (W ×ˢ c.dom)) ∧
      (∀ x ∈ W, ∀ v, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
        fderiv ℝ (fun y => F y c z a b) x v = 2 * ddc (D x v) c z a b) := by
  classical
  have hl (x : X) : ∃ L : X →ₗ[ℝ] (Y → ℝ), x ∈ W → ∀ v, L v = localCentered F φ x v := by
    by_cases hx : x ∈ W
    · obtain ⟨L,hL⟩ := centered_linear ho hp hx (hk x hx).2.1
      exact ⟨L,fun _ => hL⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose D hD using hl
  refine ⟨D,?_,?_,?_⟩
  · intro x hx v
    rw [hD x hx]
    exact centered_normal ho hp hx (hk x hx).2.1 v
  · intro v c
    have sm : ContDiffOn ℝ ∞ (fun u : X × Coord n => localMean F φ u.1 v)
        (W ×ˢ c.dom) :=
      (localMean_smooth ho hk hf hp v).comp contDiffOn_fst (fun _ h => h.1)
    apply ((localRaw_joint ho hp v c).sub sm).congr
    intro u h
    rw [hD u.1 h.1]
    rfl
  · intro x hx v c z hz a b
    rw [hD x hx,localRaw_rate ho hf hp he hx v c z hz]
    exact centered_rate ho hp hx v c z hz a b

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
  {Ω : Forms n Y}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {W : Set X}
  {F : X → Forms n Y} {φ : X → Y → ℝ}

private lemma spatial_jet_joint {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set E} {p : X → E → Z}
    (ho : IsOpen W) (hu : IsOpen U)
    (hp : ContDiffOn ℝ ∞ (fun u : X × E => p u.1 u.2) (W ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun u : X × E => fderiv ℝ (p u.1) u.2) (W ×ˢ U) := by
  let P : X × E → Z := fun u => p u.1 u.2
  let L : E →L[ℝ] X × E := (0 : E →L[ℝ] X).prod (ContinuousLinearMap.id ℝ E)
  have hP : ContDiffOn ℝ ∞ P (W ×ˢ U) := hp
  intro q h
  have hn := (ho.prod hu).mem_nhds h
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ P) q := (hP.contDiffAt hn).fderiv_right (by simp)
  apply ContDiffAt.contDiffWithinAt
  apply (hd.clm_comp (contDiffAt_const (c := L))).congr_of_eventuallyEq
  filter_upwards [hn] with u h
  have hi : HasFDerivAt (fun y : E => (u.1,y)) L u.2 :=
    (hasFDerivAt_const _ _).prodMk (ContinuousLinearMap.id ℝ E).hasFDerivAt
  have hg := (hP.contDiffAt ((ho.prod hu).mem_nhds h)).differentiableAt (by simp)
  exact (hg.hasFDerivAt.comp u.2 hi).fderiv

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [ConnectedSpace Y] in
theorem local_potential_coefficients (ho : IsOpen W) (h : Kahler Ω)
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => φ u.1 (c.param u.2)) (W ×ˢ c.dom))
    (he : ∀ x ∈ W, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      F x c z a b = Ω c z a b + 2 * ddc (φ x) c z a b)
    (c : Patch n Y) :
    ContDiffOn ℝ ∞ (fun u : X × Coord n => F u.1 c u.2) (W ×ˢ c.dom) := by
  have hΩ : ContDiffOn ℝ ∞ (fun u : X × Coord n => Ω c u.2) (W ×ˢ c.dom) :=
    (h.1 c).1.comp contDiffOn_snd (fun _ h => h.2)
  have h₁ := spatial_jet_joint (p := fun x => φ x ∘ c.param) ho c.openDom (hp c)
  have h₂ := spatial_jet_joint (p := fun x => fderiv ℝ (φ x ∘ c.param)) ho c.openDom h₁
  have hH (a b : Coord n) := (h₂.clm_apply (contDiffOn_const (c := a))).clm_apply
    (contDiffOn_const (c := b))
  apply contDiffOn_clm_apply.mpr
  intro a
  apply contDiffOn_clm_apply.mpr
  intro b
  have hd := ((hH b (Complex.I • a)).sub (hH a (Complex.I • b))).div_const (2 : ℝ)
  have hw := (hΩ.clm_apply (contDiffOn_const (c := a))).clm_apply (contDiffOn_const (c := b))
  exact (hw.add ((contDiffOn_const (c := (2 : ℝ))).mul hd)).congr
    (fun u hu => he u.1 hu.1 c u.2 hu.2 a b)

omit [ConnectedSpace Y] in
theorem local_potential_inClass (ho : IsOpen W) (h : Kahler Ω)
    (hk : ∀ x ∈ W, Kahler (F x))
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => φ u.1 (c.param u.2)) (W ×ˢ c.dom))
    (he : ∀ x ∈ W, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      F x c z a b = Ω c z a b + 2 * ddc (φ x) c z a b) :
    ∀ x ∈ W, PotentialClass Ω (F x) := by
  intro x hx
  have hs : SmoothPotential (n := n) (φ x) := by
    apply smoothFromPatches
    intro c z hz
    have ht := (hp c).contDiffAt (prod_mem_nhds (ho.mem_nhds hx) (c.openDom.mem_nhds hz))
    have hi : ContDiffAt ℝ ∞ (fun y : Coord n => (x,y)) z :=
      contDiffAt_const.prodMk contDiffAt_id
    exact ht.comp z hi
  refine ⟨h,hk x hx,(2:ℝ) • φ x,twice_smooth hs,?_⟩
  intro c z hz a b
  rw [twice_ddc hs c z hz]
  exact he x hx c z hz a b

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end
