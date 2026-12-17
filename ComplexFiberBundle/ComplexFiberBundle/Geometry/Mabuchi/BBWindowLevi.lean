import ComplexFiberBundle.Geometry.Mabuchi.BBKernelData
import ComplexFiberBundle.Geometry.Mabuchi.LocalPotentialExtension
import ComplexFiberBundle.Geometry.Mabuchi.BBTestRegular
import ComplexFiberBundle.Geometry.Mabuchi.BBConvergence
import ComplexFiberBundle.Geometry.Mabuchi.BBMax
import ComplexFiberBundle.Geometry.Mabuchi.BBLevi
import ComplexFiberBundle.Geometry.Mabuchi.BBReferenceDensity

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
open ComplexFiberBundle.Geometry.Mabuchi
open IntegralTransport MongeAmpere PotentialConnection

namespace ComplexFiberBundle.Geometry.Mabuchi.BB

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [T2Space Y]
    {φ : StripPoint n → ℝ} {K K' : Set (Coord n)}

/-- A smooth family on the whole space-time manifold, with its required
positivity and approximation properties on the smaller closed strip. -/
structure KernelLift (c : Patch n Y) (K : Set (Coord n)) (D : KernelData φ K') where
  G : ℕ → ℕ → ℝ → Y → ℝ
  smooth : ∀ R N, SmoothAlong (n:=n) univ (G R N)
  approx : ∀ R : ℕ, 1 ≤ R → ∀ᶠ N : ℕ in atTop, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K,
    |G R N p.1 (c.param p.2) - D.B R N p| ≤ ((N:ℝ) + 1)⁻¹ ∧
      ∀ a b w, 0 ≤ mixedValue 0 (localPath c (G R N)) p a b w

theorem kernel_lift (c : Patch n Y) (hK : IsCompact K) (hk : K ⊆ interior K')
    (hs : K' ⊆ c.dom) (D : KernelData φ K') :
    Nonempty (KernelLift c K D) := by
  classical
  let P := fun (R N : ℕ) (g : ℝ → Y → ℝ) =>
    ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K,
      |g p.1 (c.param p.2) - D.B R N p| ≤ ((N:ℝ) + 1)⁻¹ ∧
        ∀ a b w, 0 ≤ mixedValue 0 (localPath c g) p a b w
  have ex (R N : ℕ) : ∃ g : ℝ → Y → ℝ, SmoothAlong (n:=n) univ g ∧
      ((∃ F : ℝ → Y → ℝ, SmoothAlong (n:=n) univ F ∧ P R N F) → P R N g) := by
    by_cases h : ∃ F : ℝ → Y → ℝ, SmoothAlong (n:=n) univ F ∧ P R N F
    · obtain ⟨g,hs',h'⟩ := h
      exact ⟨g,hs',fun _ => h'⟩
    · exact ⟨fun _ _ => 0,fun _ => contDiffOn_const,fun e => (h e).elim⟩
  choose G hG ha using ex
  refine ⟨⟨G,hG,?_⟩⟩
  intro R hR
  filter_upwards [D.smooth R hR] with N hN
  apply ha
  have hε : 0 < ((N:ℝ) + 1)⁻¹ / 2 := by positivity
  obtain ⟨H,hH⟩ := hN _ hε
  have hm (p : StripPoint n) (hp : p ∈ Icc (0:ℝ) 1 ×ˢ interior K') :=
    hH p ⟨hp.1,interior_subset hp.2⟩
  obtain ⟨F,hF,hF'⟩ := extend_local_strip c K hK isOpen_interior hk
    (interior_subset.trans hs) H (fun p hp => ⟨(hm p hp).1,(hm p hp).2.2⟩) hε
  refine ⟨F,hF,?_⟩
  intro p hp
  refine ⟨?_,(hF' p hp).2⟩
  have ht := abs_sub_le (F p.1 (c.param p.2)) (H p) (D.B R N p)
  exact ht.trans ((add_le_add (hF' p hp).1 (hm p ⟨hp.1,hk hp.2⟩).2.1).trans_eq (add_halves _))

end ComplexFiberBundle.Geometry.Mabuchi.BB
end

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open Equivariant HolomorphicVariation Orbit
open Delta
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y]
    {Ω : Forms n Y} {ρ : ℕ → ℝ → Forms n Y} {U : ℝ → Y → ℝ}
    {V : ℕ → ℝ → Y → ℝ} {η : Y → ℝ} {χ : ℝ → ℝ} {A C : ℝ}


/-- Local potentials extending smoothly over the ambient manifold. Their
curvature and normalization are prescribed only on the indicated set.
The larger compact neighborhood is used for smoothing the kernel. -/
structure VolumeWindow (Ω : Forms n Y) (U : ℝ → Y → ℝ) where
  c : Patch n Y
  K : Set (Coord n)
  K' : Set (Coord n)
  compact : IsCompact K
  inner : K ⊆ interior K'
  sub : K' ⊆ c.dom
  ψ : Y → ℝ
  ℓ : Y → ℝ
  potential : SmoothPotential (n:=n) ψ
  offset : SmoothPotential (n:=n) ℓ
  curv_eq : ∀ x ∈ K, curv (ψ ∘ c.param) x = Ω c x
  log_eq : ∀ x ∈ K, ℓ ∘ c.param =ᶠ[𝓝 x] logDens (Ω c)
  data : KernelData (fun p => localPath c U p + ψ (c.param p.2)) K'

namespace VolumeWindow
variable (W : VolumeWindow Ω U)

theorem subset : W.K ⊆ W.K' := W.inner.trans interior_subset
theorem dom : W.K ⊆ W.c.dom := W.subset.trans W.sub

def cut [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] (ρ : ℝ → Forms n Y) (V : ℝ → Y → ℝ) (A C t : ℝ) (y : Y) :=
  max (logRatio Ω ρ t y) (-A - C * V t y) + W.ℓ y

def floorWeight (V : ℝ → Y → ℝ) (A C t : ℝ) (y : Y) := -A - C * V t y + W.ℓ y

variable (G : KernelLift W.c W.K W.data)

def upperWeight (V : ℝ → Y → ℝ) (R N : ℕ) (t : ℝ) (y : Y) :=
  G.G R N t y - (N:ℝ)^2 * (V t y + W.ψ y)

def compare (V : ℝ → Y → ℝ) (A C : ℝ) (R N : ℕ) (t : ℝ) (y : Y) :=
  max (W.upperWeight G V R N t y) (W.floorWeight V A C t y)

theorem continuous_cut [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] {g : ℝ → Forms n Y} {f : ℝ → Y → ℝ}
    (hp : PotentialPath Ω g f) (A C : ℝ) :
    Continuous (Function.uncurry (W.cut g f A C)) := by
  have h := continuous_joint (smooth_logRatio hp.base hp.positive hp.regular)
  exact (h.max ((continuous_const (y := -A)).sub ((continuous_const (y := C)).mul
    (continuous_joint hp.smooth)))).add (W.offset.1.comp continuous_snd)

theorem smooth_floor {f : ℝ → Y → ℝ} (hf : SmoothAlong (n:=n) univ f) (A C : ℝ) :
    SmoothAlong (n:=n) univ (W.floorWeight f A C) :=
  fun c => (contDiffOn_const.sub (contDiffOn_const.mul (hf c))).add
    (Aubin.along_const W.offset c)

theorem smooth_upper {f : ℝ → Y → ℝ} (hf : SmoothAlong (n:=n) univ f) (R N : ℕ) :
    SmoothAlong (n:=n) univ (W.upperWeight G f R N) :=
  fun c => (G.smooth R N c).sub (contDiffOn_const.mul
    ((hf c).add (Aubin.along_const W.potential c)))

theorem continuous_compare [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] {f : ℝ → Y → ℝ} (hf : SmoothAlong (n:=n) univ f)
    (A C : ℝ) (R N : ℕ) : Continuous (Function.uncurry (W.compare G f A C R N)) :=
  (continuous_joint (W.smooth_upper G hf R N)).max (continuous_joint (W.smooth_floor hf A C))

theorem upper_bound (hS : StripApproximation Ω U V) :
    ∀ᶠ R in atTop, ∀ᶠ N in atTop, ∀ᶠ j in atTop,
      ∀ p ∈ Icc (0:ℝ) 1 ×ˢ W.K,
        W.upperWeight G (V j) R N p.1 (W.c.param p.2) ≤ W.data.M + 2 := by
  have hv := (hS.compact W.c W.K W.compact W.dom).value
  filter_upwards [eventually_ge_atTop 1] with R hR
  filter_upwards [G.approx R hR,W.data.upper R hR,eventually_ge_atTop 1] with N hN hu hN₀
  have hn : 0 < N := hN₀
  have hpos : 0 < (N:ℝ)^2 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv (1 / (N:ℝ)^2) (by positivity)]
    with j hj p hp
  have ha := (abs_le.mp (hN p hp).1).2.trans
    (inv_le_one_of_one_le₀ (by simp))
  have hb := hu p ⟨hp.1,W.subset hp.2⟩
  have hc := hj p hp
  rw [Real.dist_eq] at hc
  have hd := (lt_div_iff₀ hpos).mp (abs_lt.mp hc).2
  unfold upperWeight
  change G.G R N p.1 (W.c.param p.2) - (N:ℝ)^2 *
    (localPath W.c (V j) p + W.ψ (W.c.param p.2)) ≤ _
  linarith only [ha,hb,hd]

end VolumeWindow
end ComplexFiberBundle.Geometry.Mabuchi.BB
end

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open Equivariant HolomorphicVariation Orbit
open Delta
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y]
    {Ω : Forms n Y} {ρ : ℕ → ℝ → Forms n Y} {U : ℝ → Y → ℝ}
    {V : ℕ → ℝ → Y → ℝ} {η : Y → ℝ} {χ : ℝ → ℝ} {A C : ℝ}


namespace VolumeWindow
variable (W : VolumeWindow Ω U) (G : KernelLift W.c W.K W.data)

def φ (p : StripPoint n) := localPath W.c U p + W.ψ (W.c.param p.2)

/-- The coordinate density converges at the twice differentiable points
and at the smooth ends of the path. -/
def Ready [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] (ρ : ℕ → ℝ → Forms n Y) (t : ℝ) (z : Coord n) : Prop :=
  goodPoint W.φ (t,z) ∧
    Tendsto (fun j => Real.exp (logRatio Ω (ρ j) t (W.c.param z) + logDens (Ω W.c) z))
      atTop (𝓝 (symplecticDensity (curv (fun x => W.φ (t,x)) z)))

theorem point_limits [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] (hs : StripApproximation Ω U V) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    {z : Coord n} (hz : z ∈ W.K) (hr : W.Ready ρ t z) (A C : ℝ) :
    ∃ (u : ℝ) (h : ℕ → ℝ) (b : ℕ → ℕ → ℝ),
      Tendsto (fun j => W.cut (ρ j) (V j) A C t (W.c.param z)) atTop (𝓝 u) ∧
      Tendsto h atTop (𝓝 u) ∧
      (∀ R, 1 ≤ R → Tendsto (b R) atTop (𝓝 (h R))) ∧
      (∀ R, 1 ≤ R → ∀ N, 1 ≤ N →
        Tendsto (fun j => W.compare G (V j) A C R N t (W.c.param z)) atTop (𝓝 (b R N))) := by
  have hv : Tendsto (fun j => V j t (W.c.param z)) atTop
      (𝓝 (W.φ (t,z) - W.ψ (W.c.param z))) := by
    simp only [φ,add_sub_cancel_right]
    exact (hs.compact W.c W.K W.compact W.dom).value.tendsto_at
      (show (t,z) ∈ Icc (0:ℝ) 1 ×ˢ W.K from ⟨ht,hz⟩)
  refine truncated_limits W.data (p := (t,z)) ⟨ht,W.subset hz⟩ hr.1 A C (W.ℓ (W.c.param z))
    (W.ψ (W.c.param z)) (fun j => logRatio Ω (ρ j) t (W.c.param z))
    (fun j => V j t (W.c.param z)) (fun R N => G.G R N t (W.c.param z)) hv ?_ ?_
  · rw [show W.ℓ (W.c.param z) = logDens (Ω W.c) z from (W.log_eq z hz).eq_of_nhds]
    exact hr.2
  · intro R hR
    filter_upwards [G.approx R hR] with N hN
    exact (hN (t,z) ⟨ht,hz⟩).1

private theorem max_bound {a b M : ℝ} (ha : a ≤ M) (hb : |b| ≤ M) :
    |max a b| ≤ M := by
  rw [abs_le] at *
  exact ⟨hb.1.trans (le_max_right _ _),max_le ha hb.2⟩

theorem entropy_limit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] (hp : ∀ j, PotentialPath Ω (ρ j) (V j)) (hs : StripApproximation Ω U V)
    {K : ℝ} (hK : 0 < K)
    (hV : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y, |V j t y| ≤ K)
    (hratio : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y, volumeRatio Ω (ρ j t) y ≤ K^n)
    (μ : Measure (ℝ × Y)) [IsFiniteMeasure μ]
    (hae : ∀ᵐ p ∂μ, p.1 ∈ Icc (0:ℝ) 1 ∧
      ∃ z ∈ W.K, W.c.param z = p.2 ∧ W.Ready ρ p.1 z) (A C : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ N in atTop, ∀ᶠ j in atTop,
      (∫ p : ℝ × Y, |W.cut (ρ j) (V j) A C p.1 p.2 -
        W.compare G (V j) A C R N p.1 p.2| ∂μ) ≤ ε := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn W.offset.1.continuousOn
  have hℓ (y : Y) : |W.ℓ y| ≤ |B| := by
    rw [← Real.norm_eq_abs]
    exact (hB y (mem_univ _)).trans (le_abs_self _)
  let M := |A| + |C| * K + |B| + K^n + |W.data.M| + 2
  have hM : 0 ≤ M := by unfold M; positivity
  have hf (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (y : Y) :
      |-A - C * V j t y + W.ℓ y| ≤ M := by
    have ha : |-A - C * V j t y| ≤ |A| + |C| * K := by
      refine (abs_sub _ _).trans ?_
      rw [abs_neg,abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hV j t ht y) (abs_nonneg C))
    refine (abs_add_le _ _).trans ((add_le_add ha (hℓ y)).trans ?_)
    unfold M
    linarith [pow_nonneg hK.le n,abs_nonneg W.data.M]
  refine entropy_convergence μ
    (fun j => Function.uncurry (W.cut (ρ j) (V j) A C))
    (fun R N j => Function.uncurry (W.compare G (V j) A C R N))
    (fun j => (W.continuous_cut (hp j) A C).aestronglyMeasurable)
    (fun R N j => (W.continuous_compare G (hp j).smooth A C R N).aestronglyMeasurable)
    M hM ?_ ?_ ?_
  · filter_upwards [hae] with p h j
    have hv := Real.log_le_sub_one_of_pos
      ((volumeRatio_volumeOf (hp j).base ((hp j).positive p.1)).2.1 p.2)
    change |max (Real.log (volumeRatio Ω (ρ j p.1) p.2)) (-A - C * V j p.1 p.2) + W.ℓ p.2| ≤ M
    rw [← max_add_add_right]
    refine max_bound ?_ (hf j p.1 h.1 p.2)
    have h₁ := (le_abs_self _).trans (hℓ p.2)
    unfold M
    linarith only [hv,hratio j p.1 h.1 p.2,h₁,abs_nonneg A,
      mul_nonneg (abs_nonneg C) hK.le,abs_nonneg W.data.M]
  · filter_upwards [W.upper_bound G hs] with R hR
    filter_upwards [hR] with N hN
    filter_upwards [hN] with j hj
    filter_upwards [hae] with p h
    obtain ⟨z,hz,he,_⟩ := h.2
    change |W.compare G (V j) A C R N p.1 p.2| ≤ M
    rw [← he]
    refine max_bound (le_trans (hj (p.1,z) ⟨h.1,hz⟩) ?_) (hf j p.1 h.1 _)
    unfold M
    linarith only [abs_nonneg A, mul_nonneg (abs_nonneg C) hK.le,abs_nonneg B,
      pow_nonneg hK.le n,le_abs_self W.data.M]
  · filter_upwards [hae] with p h
    obtain ⟨z,hz,he,hz'⟩ := h.2
    rcases p with ⟨t,y⟩
    change W.c.param z = y at he
    subst y
    exact W.point_limits G hs t h.1 hz hz' A C

end VolumeWindow
end ComplexFiberBundle.Geometry.Mabuchi.BB
end

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open Equivariant HolomorphicVariation Orbit
open Delta
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℕ → ℝ → Forms n Y} {U : ℝ → Y → ℝ}
    {V : ℕ → ℝ → Y → ℝ} {η : Y → ℝ} {χ : ℝ → ℝ} {A C : ℝ}


def RicciControl (Ω : Forms n Y) (C : ℝ) :=
  ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
    (∀ w, |curv (logDens (Ω c)) z w (J n w)| ≤ C * Ω c z w (J n w)) ∧
    ∀ {A : Forms n Y}, Kahler A →
      |traceA (A c z) (curv (logDens (Ω c)) z)| ≤ C * traceA (A c z) (Ω c z)

namespace VolumeWindow

variable (W : VolumeWindow Ω U) (G : KernelLift W.c W.K W.data)
    {g : ℝ → Forms n Y} {f : ℝ → Y → ℝ}

theorem offset_eq (hp : PotentialPath Ω g f) (t : ℝ) {z : Coord n} (hz : z ∈ W.K) :
    L g f (fun _ => W.ℓ) t (W.c.param z) = reference Ω g f 0 t (W.c.param z) := by
  have hx := W.dom hz
  rw [L_fixed hp.smooth hp.positive hp.regular hp.equation W.offset t W.c z hx,
    lap_chart (hp.positive t) W.offset W.c hx,curv_congr (W.log_eq z hz),
    reference_chart hp.base hp.smooth hp.positive hp.regular hp.equation 0 t W.c z hx]
  simp only [referenceIn,zero_mul,zero_add,acceleration]

theorem offset_lower (hp : PotentialPath Ω g f) (hr : RicciControl Ω C)
    (t : ℝ) {z : Coord n} (hz : z ∈ W.K) (hc : 0 ≤ acceleration g f t (W.c.param z)) :
    0 ≤ L g f (fun _ => W.ℓ) t (W.c.param z) + C * L g f (fun _ => W.ψ) t (W.c.param z) := by
  have hx := W.dom hz
  rw [L_fixed hp.smooth hp.positive hp.regular hp.equation W.offset t W.c z hx,
    lap_chart (hp.positive t) W.offset W.c hx,curv_congr (W.log_eq z hz),
    L_fixed hp.smooth hp.positive hp.regular hp.equation W.potential t W.c z hx,
    lap_chart (hp.positive t) W.potential W.c hx,W.curv_eq z hz]
  obtain ⟨hl,ht⟩ := hr W.c z hx
  have h₁ := (abs_le.mp (hl (movingW g f W.c t z))).1
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (ht (hp.positive t))).1 hc
  unfold acceleration at h₂
  linarith only [h₁,h₂]

theorem floor_lower (hp : PotentialPath Ω g f) (hr : RicciControl Ω C)
    (t : ℝ) {z : Coord n} (hz : z ∈ W.K) (hc : 0 ≤ acceleration g f t (W.c.param z))
    (A : ℝ) :
    -(C * ((n:ℝ) + 1)) * acceleration g f t (W.c.param z) ≤
      L g f (W.floorWeight f A C) t (W.c.param z) := by
  have h₁ := W.offset_lower hp hr t hz hc
  have h₂ := L_potential hp.smooth hp.positive hp.regular hp.equation W.potential t W.c z
    (W.dom hz) (W.curv_eq z hz)
  rw [L_add hp hp.smooth (Aubin.along_const W.potential)] at h₂
  have ha : SmoothAlong (n:=n) univ (fun (_ : ℝ) (_ : Y) => -A) := by
    intro c
    exact contDiffOn_const
  have hb : SmoothAlong (n:=n) univ (fun s y => C * f s y) :=
    fun c => contDiffOn_const.mul (hp.smooth c)
  have hd : SmoothAlong (n:=n) univ (fun s y => -A - C * f s y) :=
    fun c => (ha c).sub (hb c)
  unfold floorWeight
  rw [L_add hp hd (Aubin.along_const W.offset),L_sub hp ha hb,
    L_const_mul hp hp.smooth,L_only_time hp (fun _ => -A)]
  have ht : deriv (deriv (fun _ : ℝ => -A)) t = 0 := by simp
  rw [ht]
  have he := congrArg (fun r : ℝ => C * r) h₂
  unfold acceleration
  linarith only [h₁,he]

theorem upper_lower (hp : PotentialPath Ω g f) (R N : ℕ)
    (t : ℝ) {z : Coord n} (hz : z ∈ W.K) (hc : 0 ≤ acceleration g f t (W.c.param z))
    (hpsh : ∀ a b w, 0 ≤ mixedValue 0 (localPath W.c (G.G R N)) (t,z) a b w) :
    -((N:ℝ)^2 * ((n:ℝ) + 1)) * acceleration g f t (W.c.param z) ≤
      L g f (W.upperWeight G f R N) t (W.c.param z) := by
  have ha : SmoothAlong (n:=n) univ (fun s y => f s y + W.ψ y) :=
    fun c => (hp.smooth c).add (Aubin.along_const W.potential c)
  have hb : SmoothAlong (n:=n) univ (fun s y => (N:ℝ)^2 * (f s y + W.ψ y)) :=
    fun c => contDiffOn_const.mul (ha c)
  unfold upperWeight
  rw [L_sub hp (G.smooth R N) hb,L_const_mul hp ha,
    L_potential hp.smooth hp.positive hp.regular hp.equation W.potential t W.c z
      (W.dom hz) (W.curv_eq z hz)]
  have h := L_nonneg hp.smooth hp.positive hp.regular hp.equation (G.smooth R N) t
    W.c z (W.dom hz) hc hpsh
  unfold acceleration
  linarith only [h]

end VolumeWindow
end ComplexFiberBundle.Geometry.Mabuchi.BB
end
