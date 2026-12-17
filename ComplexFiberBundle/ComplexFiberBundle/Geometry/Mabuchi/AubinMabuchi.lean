import ComplexFiberBundle.Geometry.Mabuchi.AubinSegment
import ComplexFiberBundle.Analysis.ODE.SmoothParameterIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open MongeAmpere

namespace ComplexFiberBundle.Geometry.Mabuchi.Aubin

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A : Forms n Y} {u v : Y → ℝ}

open Equivariant
open private family_coeff_pos family_ratio family_ratio_chart family_volume_transport familyIntegral
  family_inCharts family_slice family_fixed_smooth from
  ComplexFiberBundle.Geometry.Mabuchi.MabuchiFiberIntegration

variable {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

def Regular (ρ : ℝ → Forms n Y) : Prop :=
  ∀ c : Patch n Y, ContDiffOn ℝ ∞
    (fun p : ℝ × Coord n => ρ p.1 c p.2) (univ ×ˢ c.dom)

def Pairing (Ω A : Forms n Y) (u : Y → ℝ) (s : ℝ) :=
  ∫ y, weight Ω A s y * u y ∂dV Ω

def SmoothFamily {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
    (f : X → Y → ℝ) : Prop :=
  ∀ c : Patch n Y, ContDiffOn ℝ ∞
    (fun p : X × Coord n => f p.1 (c.param p.2)) (univ ×ˢ c.dom)

omit [CompactSpace Y] [T2Space Y] in
lemma family_smooth (hΩ : Kahler Ω) (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (hU : SmoothAlong (n := n) univ U) :
    SmoothFamily n (fun x : ℝ × ℝ => fun y => weight Ω (ρ x.1) x.2 y * U x.1 y) := by
  intro c
  apply ContDiffOn.congr (f := fun p : (ℝ × ℝ) × Coord n =>
    volumeCoefficient (blend Ω (ρ p.1.1) p.1.2 c p.2) /
      volumeCoefficient (Ω c p.2) * U p.1.1 (c.param p.2))
  · intro p hp
    have hx : (p.1.1,p.2) ∈ univ ×ˢ c.dom := ⟨mem_univ _,hp.2⟩
    have hπ : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × Coord n => (z.1.1,z.2)) p :=
      (contDiffAt_fst.comp p contDiffAt_fst).prodMk contDiffAt_snd
    have hs : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × Coord n => z.1.2) p :=
      contDiffAt_snd.comp p contDiffAt_fst
    have hu := ((hU c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds hx)).comp p hπ
    have ht := ((hr c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds hx)).comp p hπ
    have hd : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × Coord n => Ω c z.2) p :=
      ((hΩ.1 c).1.contDiffAt (c.openDom.mem_nhds hp.2)).comp p contDiffAt_snd
    have hn : ContDiffAt ℝ ∞
        (fun z : (ℝ × ℝ) × Coord n => blend Ω (ρ z.1.1) z.1.2 c z.2) p :=
      (smooth_mul_at ((contDiffAt_const (c := 1)).sub hs) hd).add (smooth_mul_at hs ht)
    exact ((((coeffSmooth _).comp p hn).div ((coeffSmooth _).comp p hd)
      (family_coeff_pos hΩ c hp.2).ne').mul hu).contDiffWithinAt
  · intro p hp
    dsimp only
    rw [weight_chart hΩ (hρ p.1.1) c hp.2]

lemma pairing_smooth (hΩ : Kahler Ω) (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (hU : SmoothAlong (n := n) univ U) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => Pairing Ω (ρ x.1) (U x.1) x.2) :=
  contDiffOn_univ.mp (family_fixed_smooth hΩ isOpen_univ (family_smooth hΩ hρ hr hU))

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma regular_const (hA : Kahler A) : Regular (fun _ => A) := by
  intro c
  exact (hA.1 c).1.comp contDiffOn_snd fun _ h => h.2

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma along_const (hu : SmoothPotential (n := n) u) :
    SmoothAlong (n := n) univ (fun _ => u) := by
  intro c
  exact (hu.2 c).comp contDiffOn_snd fun _ h => h.2

lemma weight_cont (hΩ : Kahler Ω) (hA : Kahler A) (s : ℝ) :
    Continuous (weight Ω A s) := by
  refine (smoothFromPatches (n := n) (p := weight Ω A s) ?_).1
  intro c z hz
  have hd := (hΩ.1 c).1.contDiffAt (c.openDom.mem_nhds hz)
  have hn : ContDiffAt ℝ ∞ (blend Ω A s c) z :=
    (smooth_mul_at (contDiffAt_const (c := 1-s)) hd).add
      (smooth_mul_at (contDiffAt_const (c := s))
        ((hA.1 c).1.contDiffAt (c.openDom.mem_nhds hz)))
  apply (((coeffSmooth _).comp z hn).div ((coeffSmooth _).comp z hd)
    (family_coeff_pos hΩ c hz).ne').congr_of_eventuallyEq
  filter_upwards [c.openDom.mem_nhds hz] with w hw
  exact weight_chart hΩ hA c hw s

lemma pairing_eq (hΩ : Kahler Ω) (hA : Kahler A) (hu : SmoothPotential (n := n) u)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Pairing Ω A u s = ∫ y, u y ∂volumeOf (blend Ω A s) := by
  have hk := blend_kahler hΩ hA hs
  rw [volumeOf_eq_dV hk]
  have hg : Continuous (fun y => weight Ω A s y * u y) := (weight_cont hΩ hA s).mul hu.1
  have ht := family_volume_transport hk hΩ hu.1 hg (fun _ => rfl)
  unfold Pairing
  exact ht.symm

theorem deriv_integral (hΩ : Kahler Ω) {f : ℝ → Y → ℝ}
    (hf : SmoothFamily n f) {g : Y → ℝ} {t : ℝ}
    (hg : ∀ y, HasDerivAt (fun r => f r y) (g y) t) :
    HasDerivAt (fun r => ∫ y, f r y ∂dV Ω) (∫ y, g y ∂dV Ω) t := by
  let a : ℝ → C(Y,ℝ) := fun x => Families.pack (f x)
  have he (x : ℝ) (y : Y) : a x y = f x y :=
    Families.pack_apply (family_slice (f := f) isOpen_univ hf (mem_univ x)) y
  have hs : ContDiffAt ℝ ∞ a t := by
    apply Families.smooth (m := n)
    filter_upwards with x
    intro y
    apply (family_inCharts (f := f) isOpen_univ hf (mem_univ x) y).congr_of_eventuallyEq
    filter_upwards with z
    exact he _ _
  have dh := (hs.differentiableAt (by simp)).hasDerivAt
  have de (y : Y) : deriv a t y = g y := by
    let ev : C(Y,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ y
    have hd : HasDerivAt (fun x => f x y) (ev (deriv a t)) t :=
      (ev.hasFDerivAt.comp_hasDerivAt t dh).congr_of_eventuallyEq
        (Eventually.of_forall fun x => (he x y).symm)
    exact hd.unique (hg y)
  have hd := (familyIntegral hΩ).hasFDerivAt.comp_hasDerivAt t dh
  have eq : familyIntegral hΩ (deriv a t) = ∫ y, g y ∂dV Ω :=
    integral_congr_ae (ae_of_all _ de)
  rw [eq] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun x =>
    integral_congr_ae (ae_of_all _ (fun y => (he x y).symm)))

private lemma compose_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {g : ℝ → E} {v : E} {L : E →L[ℝ] ℝ} {t : ℝ}
    (df : HasFDerivAt f L (g t)) (dg : HasDerivAt g v t) :
    HasDerivAt (f ∘ g) (L v) t := df.comp_hasDerivAt t dg

/-- Variation of a density at a fixed point, without choosing a
normalization for the velocity potential. -/
lemma point_weight (hΩ : Kahler Ω) (hρ : ∀ t, Kahler (ρ t))
    {b : ℝ → ℝ} {t k : ℝ} (hb : b t ∈ Icc (0:ℝ) 1)
    (hu : SmoothPotential (n := n) u)
    (hr : ∀ (c : Patch n Y) z, z ∈ c.dom →
      HasDerivAt (fun r => blend Ω (ρ r) (b r) c z)
        (k • delta (u ∘ c.param) z) t) (y : Y) :
    HasDerivAt (fun r => weight Ω (ρ r) (b r) y)
      (k * linearize Ω (blend Ω (ρ t) (b t)) u y) t := by
  obtain ⟨c,hc,hy⟩ := smoothPatchCover (n := n) y
  obtain ⟨hz,he,_⟩ := readSpec c hy
  let z := reader c y
  let B := blend Ω (ρ t) (b t)
  have hB : Kahler B := blend_kahler hΩ (hρ t) hb
  let M := B c z
  let L := delta (u ∘ c.param) z
  let d := volumeCoefficient (Ω c z)
  let f := fun x : Bilinear n => volumeCoefficient x / d
  have df : HasFDerivAt f (fderiv ℝ f M) M := by
    have hd : ContDiffAt ℝ ∞ f M := by
      unfold f
      simp only [div_eq_mul_inv]
      exact (coeffSmooth M).mul contDiffAt_const
    exact (hd.differentiableAt (by simp)).hasFDerivAt
  have eq : fderiv ℝ f M L = linearize Ω B u y := by
    have hd : HasFDerivAt f (fderiv ℝ f M) (M + (0:ℝ) • L) := by
      have hh : M + (0:ℝ) • L = M := by
        ext a b
        change M a b + 0 * L a b = M a b
        ring
      rw [hh]
      exact df
    have hh : HasDerivAt (fun r => ratio Ω B u r y) (fderiv ℝ f M L) 0 := by
      apply (compose_derivative (E := Bilinear n) (f := f) (g := fun r : ℝ => M + r • L) (v := L) hd (affineLineD M L 0)).congr_of_eventuallyEq
      filter_upwards with r
      exact (congrArg (ratio Ω B u r) he.symm).trans (ratio_in_chart hΩ hB hu c hc hz r)
    exact hh.unique (ratio_deriv hΩ hB hu y)
  have h := compose_derivative (E := Bilinear n) (f := f) (g := fun r => blend Ω (ρ r) (b r) c z) (v := k • L) df (hr c z hz)
  change HasDerivAt _ (fderiv ℝ f M (k • L)) t at h
  rw [map_smul,eq,smul_eq_mul] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with r
  exact (congrArg (weight Ω (ρ r) (b r)) he.symm).trans (weight_chart hΩ (hρ r) c hz (b r))

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma blend_deriv_s
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    (s : ℝ) (c : Patch n Y) z (hz : z ∈ c.dom) :
    HasDerivAt (fun r => blend Ω A r c z)
      ((1/2:ℝ) • delta (u ∘ c.param) z) s := by
  apply (affineLineD (Ω c z) ((1/2:ℝ) • delta (u ∘ c.param) z) s).congr_of_eventuallyEq
  filter_upwards with r
  ext a b
  rw [blend_apply,he c z hz]
  change _ = Ω c z a b + r * ((1/2) * delta (u ∘ c.param) z a b)
  rw [delta_apply,ddc]
  ring

private theorem eval_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {f : ℝ → E} {d : E} {t : ℝ} (hf : HasDerivAt f d t) :
    HasDerivAt (L ∘ f) (L d) t := L.hasFDerivAt.comp_hasDerivAt t hf

private theorem affine_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {d : E} {t : ℝ} (hf : HasDerivAt f d t) (A : E) (s : ℝ) :
    HasDerivAt (fun r => A + s • f r) (s • d) t :=
  (hf.const_smul s).const_add A

lemma blend_deriv_t
    (hr : Regular ρ) (hU : SmoothAlong (n := n) univ U)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (s t : ℝ) (c : Patch n Y) z (hz : z ∈ c.dom) :
    HasDerivAt (fun r => blend Ω (ρ r) s c z)
      ((s/2) • delta (timePotential U t ∘ c.param) z) t := by
  let f := fun r => ρ r c z
  have hf : ContDiffAt ℝ ∞ f t :=
    ((hr c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds
      (show (t,z) ∈ univ ×ˢ c.dom from ⟨mem_univ _,hz⟩))).comp t
      (contDiffAt_id.prodMk contDiffAt_const)
  have df : HasDerivAt f (deriv f t) t := (hf.differentiableAt (by simp)).hasDerivAt
  have dh : s • deriv f t = (s/2) • delta (timePotential U t ∘ c.param) z := by
    ext a b
    let ev : Bilinear n →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ b).comp
      (ContinuousLinearMap.apply ℝ (Coord n →L[ℝ] ℝ) a)
    have hp' := eval_derivative (E := Bilinear n) (f := f) (d := deriv f t) ev df
    have hp : HasDerivAt (fun r => ρ r c z a b) (deriv f t a b) t := hp'
    have hq := (hasDerivAt_realDDC hU (t := t) univ_mem c z hz a b).div_const 2
    have hq' : HasDerivAt (fun r => ρ r c z a b) (ddc (timePotential U t) c z a b) t := by
      have hh := hq.const_add (Ω c z a b)
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
      apply hh.congr_of_eventuallyEq
      filter_upwards with r
      rw [he r c z hz];ring
    change s * deriv f t a b = s/2 * delta (timePotential U t ∘ c.param) z a b
    rw [hp.unique hq',delta_apply,ddc]
    ring
  rw [← dh]
  exact affine_derivative df ((1-s) • Ω c z) s

open private variation rate rate_cont from
  ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma smooth_line {f : ℝ × ℝ → Y → ℝ} (hf : SmoothFamily n f)
    {l : ℝ → ℝ × ℝ} (hl : ContDiff ℝ ∞ l) :
    SmoothFamily n (fun s => f (l s)) := by
  intro c
  exact (hf c).comp (((hl.comp contDiff_fst).prodMk contDiff_snd).contDiffOn)
    (fun p hp => ⟨mem_univ _,hp.2⟩)

lemma pairing_deriv_s (hΩ : Kahler Ω) (hA : Kahler A)
    (hu : SmoothPotential (n := n) u) (hv : SmoothPotential (n := n) v)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (Pairing Ω A v)
      ((1/2:ℝ) * ∫ y, v y * linearize Ω (blend Ω A s) u y ∂dV Ω) s := by
  let f := fun r y => weight Ω A r y * v y
  have hf : SmoothFamily n f :=
    smooth_line (family_smooth hΩ (fun _ => hA) (regular_const hA) (along_const hv))
      (l := fun r => (0,r)) (contDiff_const.prodMk contDiff_id)
  have h (y : Y) : HasDerivAt (fun r => f r y)
      ((1/2:ℝ) * (v y * linearize Ω (blend Ω A s) u y)) s := by
    have hp := point_weight hΩ (fun _ => hA) (b := id) hs hu (blend_deriv_s he s) y
    exact (hp.mul_const (v y)).congr_deriv (by simp only [id_eq];ring)
  have hd := deriv_integral hΩ hf h
  rw [integral_const_mul] at hd
  exact hd

lemma pairing_deriv_t (hΩ : Kahler Ω) (hρ : ∀ t, Kahler (ρ t))
    (hr : Regular ρ) (hU : SmoothAlong (n := n) univ U)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (fun r => Pairing Ω (ρ r) (U r) s)
      (Pairing Ω (ρ t) (timePotential U t) s +
        s/2 * ∫ y, U t y * linearize Ω (blend Ω (ρ t) s) (timePotential U t) y ∂dV Ω) t := by
  let v := timePotential U t
  let B := blend Ω (ρ t) s
  let f := fun r y => weight Ω (ρ r) s y * U r y
  let L := linearize Ω B v
  let g := fun y => weight Ω (ρ t) s y * v y
  have hv : SmoothPotential (n := n) v := smoothTime hU univ_mem
  have hB : Kahler B := blend_kahler hΩ (hρ t) hs
  have hf : SmoothFamily n f :=
    smooth_line (family_smooth hΩ hρ hr hU) (l := fun r => (r,s))
      (contDiff_id.prodMk contDiff_const)
  have hd (y : Y) : HasDerivAt (fun r => f r y) (g y + s/2 * (U t y * L y)) t := by
    have hp := point_weight hΩ hρ (b := fun _ => s) (t := t) hs hv (blend_deriv_t hr hU he s t) y
    apply (hp.mul (timeAt hU univ_mem y)).congr_deriv
    unfold g L B v
    ring
  have hL : Continuous L := rate_cont hΩ (variation hB hv).1 (rate hΩ hB hv)
  have hg : Continuous g := (weight_cont hΩ (hρ t) s).mul hv.1
  have hI := deriv_integral hΩ hf hd
  have hg' : Integrable g (dV Ω) := continuous_integrable hΩ hg
  have hi : Integrable (fun y => s/2 * (U t y * L y)) (dV Ω) :=
    continuous_integrable hΩ (continuous_const.mul
      ((smoothSlice hU (t := t) univ_mem).1.mul hL))
  rw [integral_add hg' hi,integral_const_mul] at hI
  unfold Pairing
  exact hI

/-- The mixed partials of the one-form on potentials agree. -/
theorem radial_identity (hΩ : Kahler Ω) (hρ : ∀ t, Kahler (ρ t))
    (hr : Regular ρ) (hU : SmoothAlong (n := n) univ U)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (fun r => r * Pairing Ω (ρ t) (timePotential U t) r)
      (deriv (fun r => Pairing Ω (ρ r) (U r) s) t) s := by
  have hv := smoothTime hU (t := t) univ_mem
  have hu := smoothSlice hU (t := t) univ_mem
  have h := (hasDerivAt_id' s).mul (pairing_deriv_s hΩ (hρ t) hu hv (he t) hs)
  rw [green_symmetry hΩ (blend_kahler hΩ (hρ t) hs) hu hv] at h
  rw [(pairing_deriv_t hΩ hρ hr hU he hs t).deriv]
  exact h.congr_deriv (by ring)

open NonlinearHodge.PaperGeometry

/-- The line integral formula uses the actual Kähler volumes at every
point of the straight segment, including its endpoints. -/
theorem AM_eq (hΩ : Kahler Ω) (hu : SmoothPotential (n := n) u)
    (hA : Kahler A)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b) :
    AM Ω u = ∫ s in (0:ℝ)..1, Pairing Ω A u s := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  rw [pairing_eq hΩ hA hu hs,blend_eq hΩ hA he]

private theorem interchange (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (g : ℝ → ℝ) (t : ℝ)
    (hg : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt g (deriv (fun r => f (r,s)) t) s) :
    HasDerivAt (fun r => ∫ s in (0:ℝ)..1, f (r,s)) (g 1 - g 0) t := by
  let D (s : ℝ) := (fderiv ℝ f (t,s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have hd := hasFDerivAt_parameterIntervalIntegral f (hf.of_le (by simp)) 0 1 t
  have h : HasDerivAt (fun r => ∫ s in (0:ℝ)..1, f (r,s))
      ((∫ s in (0:ℝ)..1, D s) 1) t := hd.hasDerivAt
  have hc : Continuous D := ((hf.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  apply h.congr_deriv
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable (μ := volume) 0 1) 1]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    ((hc.clm_apply continuous_const).intervalIntegrable 0 1)
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  have hp : HasFDerivAt (fun r : ℝ => (r,s)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const s t)
  have dq : HasDerivAt (fun r => f (r,s)) (D s 1) t :=
    ((hf.differentiable (by simp) (t,s)).hasFDerivAt.comp t hp).hasDerivAt
  exact (hg s hs).congr_deriv dq.deriv

theorem AM_deriv (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t : ℝ) :
    HasDerivAt (fun r => AM Ω (U r)) (∫ y, timePotential U t y ∂volumeOf (ρ t)) t := by
  let f := fun p : ℝ × ℝ => Pairing Ω (ρ p.1) (U p.1) p.2
  let g := fun s => s * Pairing Ω (ρ t) (timePotential U t) s
  have hd := interchange f (pairing_smooth hΩ hρ hr hU) g t
    (fun _ hs => radial_identity hΩ hρ hr hU he hs t)
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have eq : g 1 - g 0 = ∫ y, timePotential U t y ∂volumeOf (ρ t) := by
    unfold g
    rw [one_mul,zero_mul,sub_zero,
      pairing_eq hΩ (hρ t) (smoothTime hU (t := t) univ_mem) h₁,blend_one]
  have ef := funext fun r => AM_eq hΩ (smoothSlice hU (t := r) univ_mem) (hρ r) (he r)
  rw [ef]
  unfold f at hd
  dsimp only at hd
  exact hd.congr_deriv eq

theorem AM_constant (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (hn : ∀ t, (∫ y, timePotential U t y ∂volumeOf (ρ t)) = 0)
    (t : ℝ) : AM Ω (U t) = AM Ω (U 0) :=
  is_const_of_deriv_eq_zero (fun r => (AM_deriv hΩ hU hρ hr he r).differentiableAt)
    (fun r => (AM_deriv hΩ hU hρ hr he r).deriv.trans (hn r)) t 0

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma ddc_plus (u : Y → ℝ) (r : ℝ) :
    (ddc (fun y => u y + r) : Components n Y) = ddc u := by
  funext c z a b
  have h : fderiv ℝ ((fun y => u y + r) ∘ c.param) = fderiv ℝ (u ∘ c.param) := by
    funext x
    let f := u ∘ c.param
    change fderiv ℝ (fun z => f z + r) x = fderiv ℝ f x
    by_cases hd : DifferentiableAt ℝ f x
    · exact (hd.hasFDerivAt.add_const r).fderiv
    · have hh : ¬DifferentiableAt ℝ (fun z => f z + r) x := by
        intro h'
        apply hd
        simpa only [add_sub_cancel_right] using h'.sub_const r
      rw [fderiv_zero_of_not_differentiableAt hh, fderiv_zero_of_not_differentiableAt hd]
  unfold ddc
  rw [h]

theorem volume_eq (hΩ : Kahler Ω) (hu : SmoothPotential (n := n) u)
    (hA : Kahler A)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b) :
    (volumeOf A).real univ = (volumeOf Ω).real univ := by
  let v := fun _ : Y => (1:ℝ)
  have hv : SmoothPotential (n := n) v := ⟨continuous_const, fun _ => contDiffOn_const⟩
  have hd (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) : HasDerivAt (Pairing Ω A v) 0 s := by
    rw [uIcc_of_le zero_le_one] at hs
    have h := pairing_deriv_s hΩ hA hu hv he hs
    rw [green hΩ (blend_kahler hΩ hA hs) hu hv] at h
    have he' : gradientAction (blend Ω A s) u v = 0 := by
      funext y
      let c := selectedChart n y
      let z := reader c y
      change fderiv ℝ (fun _ : Coord n => (1:ℝ)) z _ = 0
      simp
    simpa only [he',Pi.zero_apply,neg_zero,integral_zero,mul_zero] using h
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun _ => (0:ℝ)) hd intervalIntegrable_const
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  rw [pairing_eq hΩ hA hv h₀,pairing_eq hΩ hA hv h₁,blend_zero,blend_one] at hh
  simpa [v] using sub_eq_zero.mp (show (∫ y, v y ∂volumeOf A) -
      (∫ y, v y ∂volumeOf Ω) = 0 from by simpa using hh.symm)

theorem AM_add_const (hΩ : Kahler Ω) (hu : SmoothPotential (n := n) u)
    (hA : Kahler A)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    (r : ℝ) : AM Ω (fun y => u y + r) = AM Ω u + r * (volumeOf Ω).real univ := by
  let U := fun t y => u y + t
  have hU : SmoothAlong (n := n) univ U := by
    intro c
    exact ((along_const hu) c).add contDiffOn_fst
  have he' (t : ℝ) (c : Patch n Y) (z) (hz : z ∈ c.dom) (a b) :
      A c z a b = Ω c z a b + ddc (U t) c z a b := by
    unfold U
    rw [ddc_plus,he c z hz]
  have hd (t : ℝ) : HasDerivAt (fun s => AM Ω (U s)) ((volumeOf Ω).real univ) t := by
    have hh := AM_deriv hΩ hU (fun _ => hA) (regular_const hA) he' t
    have ht : timePotential U t = fun _ => 1 :=
      funext (fun y => ((hasDerivAt_id' t).const_add (u y)).deriv)
    rw [ht] at hh
    simpa [volume_eq hΩ hu hA he] using hh
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun _ => (volumeOf Ω).real univ) (a := 0) (b := r)
    (fun t _ => hd t) intervalIntegrable_const
  have hz : U 0 = u := by ext y;simp [U]
  rw [hz] at h
  exact sub_eq_iff_eq_add'.mp (by simpa [smul_eq_mul] using h.symm)

end ComplexFiberBundle.Geometry.Mabuchi.Aubin
end
