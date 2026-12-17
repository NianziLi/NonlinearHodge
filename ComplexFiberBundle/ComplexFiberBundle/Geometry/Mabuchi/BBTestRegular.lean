import ComplexFiberBundle.Geometry.Mabuchi.BBGreenData
import ComplexFiberBundle.Geometry.Mabuchi.DeltaTruncation
import Batteries.Tactic.OpenPrivate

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
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

variable {h : ℝ → Y → ℝ}

/-- Space-time test with independent spatial and time factors. -/
def tensorTest (χ : ℝ → ℝ) (η : Y → ℝ) (t : ℝ) (y : Y) := χ t * η y

/-- Pair the linearized homogeneous Monge–Ampère operator with a
continuous weight. This definition includes both boundary terms. -/
def flux (ρ : ℝ → Forms n Y) (U : ℝ → Y → ℝ)
    (χ : ℝ → ℝ) (η : Y → ℝ) (h : ℝ → Y → ℝ) : ℝ :=
  (∫ t in (0:ℝ)..1, ∫ y, h t y * L ρ U (tensorTest χ η) t y ∂volumeOf (ρ t)) +
  deriv χ 0 * (∫ y, h 0 y * η y ∂volumeOf (ρ 0)) -
  deriv χ 1 * (∫ y, h 1 y * η y ∂volumeOf (ρ 1))

/-- A test function need only vanish at the two ends. -/
structure TimeTest (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  nonneg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ χ t
  left : χ 0 = 0
  right : χ 1 = 0

structure PotentialPath (Ω : Forms n Y) (ρ : ℝ → Forms n Y) (U : ℝ → Y → ℝ) : Prop where
  base : Kahler Ω
  smooth : SmoothAlong (n:=n) univ U
  positive : ∀ t, Kahler (ρ t)
  regular : Aubin.Regular ρ
  equation : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
    ρ t c z a b = Ω c z a b + ddc (U t) c z a b

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem smooth_tensor {χ : ℝ → ℝ} {η : Y → ℝ} (ht : ContDiff ℝ ∞ χ)
    (hs : SmoothPotential (n:=n) η) : SmoothAlong (n:=n) univ (tensorTest χ η) := by
  intro c
  exact (ht.comp_contDiffOn contDiffOn_fst).mul (Aubin.along_const hs c)

omit [CompactSpace Y] [T2Space Y] in
theorem continuous_joint (hs : SmoothAlong (n:=n) univ h) :
    Continuous (fun p : ℝ × Y => h p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨c,hc,hp⟩ := smoothPatchCover (n:=n) p.2
  have ht : ContinuousAt (fun z : ℝ × Y => (z.1,reader c z.2)) p :=
    continuousAt_fst.prodMk ((hc.2.continuousOn.continuousAt (c.openImage.mem_nhds hp)).comp continuousAt_snd)
  have hm := (hs c).continuousOn.continuousAt
    ((isOpen_univ.prod c.openDom).mem_nhds
      (show (p.1,reader c p.2) ∈ univ ×ˢ c.dom from ⟨trivial,(readSpec c hp).1⟩))
  apply (hm.comp (f:=fun q : ℝ × Y => (q.1,reader c q.2)) ht).congr_of_eventuallyEq
  have hq : ∀ᶠ q : ℝ × Y in 𝓝 p, q.2 ∈ chartSet c := continuousAt_snd (c.openImage.mem_nhds hp)
  filter_upwards [hq] with q hq
  exact congrArg (h q.1) (readSpec c hq).2.1.symm

theorem continuous_ratio (hp : PotentialPath Ω ρ U) :
    Continuous (fun p : ℝ × Y => volumeRatio Ω (ρ p.1) p.2) := by
  have h := continuous_joint (smooth_logRatio hp.base hp.positive hp.regular)
  apply h.rexp.congr
  intro p
  exact Real.exp_log ((volumeRatio_volumeOf hp.base (hp.positive p.1)).2.1 p.2)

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
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

variable {h : ℝ → Y → ℝ}

open private spatialSectionRegular evaluateSecond from
  ComplexFiberBundle.Geometry.Mabuchi.PotentialTimeCalculus

omit [CompactSpace Y] [T2Space Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem spatialSecond (hh : SmoothAlong (n:=n) univ h) (c : Patch n Y) (a b : Coord n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord n =>
      fderiv ℝ (fderiv ℝ (h p.1 ∘ c.param)) p.2 a b) (univ ×ˢ c.dom) := by
  let F := fun s => h s ∘ c.param
  have h₁ := spatialSectionRegular (P:=F) isOpen_univ c.openDom (hh c) b
  have h₂ := spatialSectionRegular (P:=fun s z => fderiv ℝ (F s) z b)
    isOpen_univ c.openDom h₁ a
  apply h₂.congr
  intro p hp
  have hm : ContDiffAt ℝ ∞ (F p.1) p.2 :=
    ((hh c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds hp)).comp p.2 (f:=fun y => (p.1,y))
      (contDiffAt_const.prodMk contDiffAt_id)
  exact (evaluateSecond hm b a).symm

theorem smooth_laplacian (hp : PotentialPath Ω ρ U)
    (hh : SmoothAlong (n:=n) univ h) :
    SmoothAlong (n:=n) univ (fun t => lap (ρ t) (h t)) := by
  intro c
  apply ContDiffOn.congr (f := fun p : ℝ × Coord n =>
    traceA (ρ p.1 c p.2) (curv (h p.1 ∘ c.param) p.2))
  · intro p hq
    have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (ρ p.1 c p.2) :=
      (local_invertible ((hp.positive p.1).1 c) hq.2).contDiffAt_map_inverse
    have hd := (hp.regular c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds hq)
    apply ContDiffAt.contDiffWithinAt
    unfold traceA
    apply ContDiffAt.sum
    intro ij _
    apply ContDiffAt.mul
    · have ht := (hi.comp p hd).clm_apply (contDiffAt_const (c := delta ij.1))
      exact contDiffAt_const.mul ((delta ij.2).contDiff.contDiffAt.comp p ht)
    · simp_rw [curv_apply]
      exact (((spatialSecond hh c _ _).sub (spatialSecond hh c _ _)).div_const 2).contDiffAt
        ((isOpen_univ.prod c.openDom).mem_nhds hq)
  · intro p hq
    exact lap_chart (hp.positive p.1) (smoothSlice hh univ_mem) c hq.2

theorem smooth_hamiltonian (hp : PotentialPath Ω ρ U)
    (hh : SmoothAlong (n:=n) univ h) :
    SmoothAlong (n:=n) univ (fun t => Z (ρ t) (timePotential U t) (h t)) := by
  intro c
  apply ContDiffOn.congr (f := fun p : ℝ × Coord n =>
    fderiv ℝ (h p.1 ∘ c.param) p.2 (ZField (ρ p.1) (timePotential U p.1) c p.2))
  · intro p hq
    have hz := (J n).contDiff.contDiffAt.comp p
      ((contDiffAt_const (c:=(1/2:ℝ))).smul
        (field_smooth hp.positive hp.regular (smooth_time hp.smooth) c (q:=p) hq.2))
    exact ((spatial_smooth hh c hq.2).clm_apply hz).contDiffWithinAt
  · intro p hq
    exact Z_chart (hp.positive p.1) (smoothTime hp.smooth univ_mem)
      (smoothSlice hh univ_mem) c hq.2

theorem smooth_L (hp : PotentialPath Ω ρ U)
    (hh : SmoothAlong (n:=n) univ h) : SmoothAlong (n:=n) univ (L ρ U h) := by
  have ha := smooth_D hp.smooth hp.positive hp.regular (smooth_time hp.smooth)
  have hh₁ := smooth_D hp.smooth hp.positive hp.regular
    (smooth_D hp.smooth hp.positive hp.regular hh)
  have hh₂ := smooth_hamiltonian hp (smooth_hamiltonian hp hh)
  have hh₃ := smooth_gradient hp.positive hp.regular ha hh
  intro c
  exact (((hh₁ c).add (hh₂ c)).add (contDiffOn_const.mul (hh₃ c))).add
    ((ha c).mul (smooth_laplacian hp hh c))

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
