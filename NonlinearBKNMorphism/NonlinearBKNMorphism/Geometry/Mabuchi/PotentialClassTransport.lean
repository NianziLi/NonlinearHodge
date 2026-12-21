import NonlinearBKNMorphism.Geometry.Mabuchi.MabuchiTestFunctions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Manifold Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative

namespace ComplexFiberBundle.Geometry.Mabuchi.ClassGeometry
open IntegralTransport

set_option maxHeartbeats 2400000

/- Li–Sheng, arXiv:2602.13838v3, §5, Harmonic maps to (ℋ₀,g_{L²}),
   near Proposition 5.27, line 2212. This is the integral differentiation
   step in the normalized-potential description of the Mabuchi connection.

   The fixed-time gradient is the one in KahlerVolumeLieDerivative.
   Coordinate translations give the integrated Lie derivative identity.
   Compactness and smooth cutoffs assemble that identity on Y. The test
   family has no normalization requirement. -/

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [T2Space Y] [CompactSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- Volume differentiation is local. No singular cohomology representative is required. -/
theorem variationFromKahler
    (T : Set ℝ) (om : ℝ → Forms n Y) (u : ℝ → Y → ℝ)
    (hclass : ∀ t ∈ T, Kahler (om t))
    (_hcurve : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun p : ℝ × Coord n => om p.1 c p.2) (Set.prod T c.dom))
    (hpot : ∀ t ∈ T, SmoothPotential (n := n) (u t))
    (_hmean : ∀ t ∈ T, (∫ y, u t y ∂(dV (om t))) = 0)
    (hvel : ∀ t ∈ T, ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
      ∀ a b : Coord n, HasDerivAt (fun s => om s c z a b)
        (2 * ddc (u t) c z a b) t) :
    (∀ y : Y, ∃ c : Patch n Y, y ∈ c.param '' c.dom) ∧
    (∀ (c d : Patch n Y) (z : Coord n), z ∈ c.dom →
      c.param z ∈ d.param '' d.dom →
      ∃ g : Coord n → Coord n,
        g z ∈ d.dom ∧ DifferentiableAt ℂ g z ∧
        (∀ᶠ x in 𝓝 z, c.param x = d.param (g x)) ∧
        ∀ t ∈ T, ∀ P : Coord n →L[ℝ] Coord n,
          volumeCoefficient (frameForm (om t c z) P) =
          volumeCoefficient (frameForm (om t d (g z)) ((fderiv ℝ g z).comp P))) ∧
    ∀ t ∈ T, ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
      let f := u t ∘ c.param
      let W := localGrad (om t c) f
      (∀ a b : Coord n, metricOf n (om t c z) a b = metricOf n (om t c z) b a) ∧
      metricOf n (om t c z) (W z) = fderiv ℝ f z ∧
      om t c z (W z) = dcOne f z ∧
      (∀ a b : Coord n, HasDerivAt (fun s => om s c z a b)
          (lieTwo (om t c) W z a b) t ∧
        lieTwo (om t c) W z a b = exteriorOne (dcOne f) z a b ∧
        lieTwo (om t c) W z a b = 2 * ddc (u t) c z a b) ∧
      HasDerivAt (fun s => volumeCoefficient (om s c z))
        (lieVolume (om t c) W z) t ∧
      ∀ P : Coord n →L[ℝ] Coord n,
        HasDerivAt (fun s => volumeCoefficient (frameForm (om s c z) P))
          (lieVolumeInFrame (om t c) W z P) t := by
  have hK (t : ℝ) (ht : t ∈ T) : Kahler (om t) :=
    hclass t ht
  refine variationOnOpenCharts T om u ?_ ?_ ?_ hvel
  · intro t ht c
    exact ((localKahler_iff_zeroExtended c.dom (om t c)).mp ((hK t ht).1 c)).2
  · intro t ht
    exact (hK t ht).2
  · intro t ht
    exact (smoothPotential_iff_chartwise (n := n) (u t)).mp (hpot t ht)

private lemma changeSmooth (c d : Patch n Y) (hsc : SmoothPatch c) (hsd : SmoothPatch d)
    {z : Coord n} (hz : z ∈ c.dom) (hy : c.param z ∈ chartSet d) :
    ContDiffAt ℝ ∞ (changeParam c d) z := by
  have ha : ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ (changeParam c d) z :=
    (hsd.2.contMDiffAt (d.openImage.mem_nhds hy)).comp z
      (hsc.1.contMDiffAt (c.openDom.mem_nhds hz))
  have hc : ContDiffAt ℂ ∞ (changeParam c d) z := contMDiffAt_iff_contDiffAt.mp ha
  first
  | exact hc.restrict_scalars ℝ
  | exact hc.restrictScalars ℝ

private structure Cutoff (p : Y) where
  chart : Patch n Y
  regular : SmoothPatch chart
  K : Set (RealCoord n)
  compact : IsCompact K
  inside : K ⊆ realDom chart
  weight : Y → ℝ
  supported : ∀ y ∉ paramR chart '' K, weight y = 0
  smooth : ∀ (d : Patch n Y), SmoothPatch d → ∀ z ∈ d.dom,
    ContDiffAt ℝ ∞ (weight ∘ d.param) z
  one : ∀ᶠ y in 𝓝 p, weight y = 1

private lemma cutoff_exists (p : Y) : Nonempty (Cutoff (n := n) p) := by
  classical
  obtain ⟨c,hreg,hp⟩ := smoothPatchCover (n := n) p
  let x := invR c p
  obtain ⟨r,hr,hsub⟩ := smallBall c (inv_mem c hp)
  let K := closedBall x r
  have hk : IsCompact K := isCompact_closedBall _ _
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let w := fun y => if y ∈ chartSet c then b (invR c y) else 0
  have hw (y) (hy : y ∉ paramR c '' K) : w y = 0 := by
    by_cases hm : y ∈ chartSet c
    · change (if y ∈ chartSet c then b (invR c y) else 0) = 0
      rw [if_pos hm]
      have hn : invR c y ∉ K := fun h => hy ⟨_,h,param_inv c hm⟩
      have hdist : r < dist (invR c y) x := lt_of_not_ge (fun h => hn (mem_closedBall.mpr h))
      exact b.zero_of_le_dist hdist.le
    · exact if_neg hm
  refine ⟨⟨c,hreg,K,hk,hsub,w,hw,?_,?_⟩⟩
  · intro d hd z hz
    by_cases hmem : d.param z ∈ chartSet c
    · have ht := changeSmooth d c hd hreg hz hmem
      have hcoord : ContDiffAt ℝ ∞ (fun a => invR c (d.param a)) z :=
        (clmAt (realAxes n).symm.toContinuousLinearMap _).comp z ht
      have hb : ContDiff ℝ ∞ (b : RealCoord n → ℝ) := b.contDiff
      have hg : ContDiffAt ℝ ∞ (fun a => b (invR c (d.param a))) z :=
        hb.contDiffAt.comp z hcoord
      apply hg.congr_of_eventuallyEq
      filter_upwards [(d.hol z hz).continuousAt.tendsto (c.openImage.mem_nhds hmem)] with a ha
      exact if_pos ha
    · have hn : d.param z ∉ paramR c '' K := by
        rintro ⟨a,ha,he⟩
        exact hmem (he ▸ param_mem c (hsub ha))
      have ho := (compact_image c hk hsub).isClosed.isOpen_compl
      have h0 : ContDiffAt ℝ ∞ (fun _ : Coord n => (0 : ℝ)) z := contDiffAt_const
      apply h0.congr_of_eventuallyEq
      filter_upwards [(d.hol z hz).continuousAt.tendsto (ho.mem_nhds hn)] with a ha
      exact hw _ ha
  · have hball : closedBall x b.rIn ∈ 𝓝 (invR c p) := closedBall_mem_nhds _ b.rIn_pos
    filter_upwards [c.openImage.mem_nhds hp,(inv_cont c hp).tendsto hball] with y hy hb
    change (if y ∈ chartSet c then b (invR c y) else 0) = 1
    have hy' : y ∈ chartSet c := hy
    have hb' : invR c y ∈ closedBall x b.rIn := hb
    rw [if_pos hy']
    exact b.one_of_mem_closedBall hb'

private lemma cutFamily {T : Set ℝ} {f : ℝ → Y → ℝ} (hf : TestFamily (n := n) T f)
    {p : Y} (b : Cutoff (n := n) p) :
    TestFamily (n := n) T (fun s y => b.weight y * f s y) := by
  intro s hs c hreg z hz
  have hsnd : ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => q.2) (s,z) := contDiffAt_snd
  have hw := (b.smooth c hreg z hz).comp (s,z) hsnd
  have hmul := hw.mul (hf s hs c hreg z hz)
  exact hmul

private lemma finiteTransport {T : Set ℝ} {t : ℝ} {om : ℝ → Forms n Y} {u : Y → ℝ}
    (v : FirstVariation om u t) (ht : T ∈ 𝓝 t)
    (hk : ∀ s ∈ T, Kahler (om s)) (hr : SmoothDensities T om)
    (b : ∀ p : Y, Cutoff (n := n) p) (I : Finset Y) (f : ℝ → Y → ℝ)
    (hf : TestFamily (n := n) T f)
    (hz : ∀ y, (∀ i ∈ I, (b i).weight y ≠ 1) → ∀ s, f s y = 0) :
    HasDerivAt (fun s => ∫ y, f s y ∂dV (om s))
      (∫ y, term (om t) u f t y ∂dV (om t)) t := by
  classical
  have ht' : t ∈ T := mem_of_mem_nhds ht
  induction I using Finset.induction_on generalizing f with
  | empty =>
    have hf0 : f = (fun _ _ => (0 : ℝ)) := by
      funext s y
      exact hz y (by simp) s
    subst f
    have hzero : term (om t) u (fun _ _ => 0) t = (fun _ => (0 : ℝ)) := by
      funext y
      exact termZero _ _ _ _ isClosed_empty (fun _ _ _ => rfl) (Set.notMem_empty y)
    simp only [hzero,integral_zero]
    exact hasDerivAt_const _ _
  | @insert i I hi ih =>
    let g := fun s y => (b i).weight y * f s y
    let q := fun s y => f s y - g s y
    have hg : TestFamily (n := n) T g := cutFamily hf (b i)
    have hq : TestFamily (n := n) T q := familySub hf hg
    have hgs (s) (y) (hy : y ∉ paramR (b i).chart '' (b i).K) : g s y = 0 := by
      change (b i).weight y * f s y = 0
      rw [(b i).supported y hy,zero_mul]
    have hqs (y) (hy : ∀ j ∈ I, (b j).weight y ≠ 1) (s) : q s y = 0 := by
      change f s y - (b i).weight y * f s y = 0
      by_cases hiy : (b i).weight y = 1
      · rw [hiy,one_mul,sub_self]
      · have h0 := hz y (by
          intro j hj
          rcases Finset.mem_insert.mp hj with he | hm
          · subst j
            exact hiy
          · exact hy j hm) s
        rw [h0,mul_zero,sub_self]
    have hdg := localIntegralTransport v ht hk hr hg (b i).chart (b i).regular
      (b i).compact (b i).inside hgs
    have hdq := ih q hq hqs
    have hsum : (∫ y, term (om t) u f t y ∂dV (om t)) =
        (∫ y, term (om t) u g t y ∂dV (om t)) + (∫ y, term (om t) u q t y ∂dV (om t)) := by
      rw [← integral_add (continuous_integrable v.kahler (termContinuous v hg ht'))
        (continuous_integrable v.kahler (termContinuous v hq ht'))]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        have he : term (om t) u q t y = term (om t) u f t y - term (om t) u g t y :=
          termSub v hf hg ht' y
        change term (om t) u f t y = term (om t) u g t y + term (om t) u q t y
        rw [he]
        ring
    rw [hsum]
    apply (hdg.add hdq).congr_of_eventuallyEq
    filter_upwards [ht] with s hs
    change (∫ y, f s y ∂dV (om s)) = (∫ y, g s y ∂dV (om s)) + (∫ y, q s y ∂dV (om s))
    rw [← integral_add (continuous_integrable (hk s hs) (familyContinuous hg hs))
      (continuous_integrable (hk s hs) (familyContinuous hq hs))]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change f s y = g s y + (f s y - g s y)
      ring

/-- Differentiation against the varying Kähler volume at any time in the
    interior of the parameter domain. The imported ddc uses half the
    normalization dᶜf = -df ∘ J, accounting for the 2 in hvel. The test
    function f need not have zero mean. -/
theorem integralFromKahler (T : Set ℝ)
    (om : ℝ → Forms n Y) (u f : ℝ → Y → ℝ)
    (hH : ∀ s ∈ T, Kahler (om s))
    (hom : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun p : ℝ × Coord n => om p.1 c p.2) (T ×ˢ c.dom))
    (hu : ∀ s ∈ T, SmoothPotential (n := n) (u s))
    (hmean : ∀ s ∈ T, (∫ y, u s y ∂dV (om s)) = 0)
    (hvel : ∀ s ∈ T, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b : Coord n,
      HasDerivAt (fun r => om r c z a b) (2 * ddc (u s) c z a b) s)
    (hf : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun p : ℝ × Coord n => f p.1 (c.param p.2)) (T ×ˢ c.dom))
    (t : ℝ) (ht : T ∈ 𝓝 t) :
    HasDerivAt (fun s => ∫ y, f s y ∂dV (om s))
      (∫ y, deriv (fun s => f s y) t - gradientAction (om t) (u t) (f t) y ∂dV (om t)) t := by
  classical
  let S := interior T
  have hS : S ∈ 𝓝 t := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr ht)
  have htT : t ∈ T := mem_of_mem_nhds ht
  have htS : t ∈ S := mem_of_mem_nhds hS
  have hprod (s : ℝ) (hs : s ∈ S) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
      T ×ˢ c.dom ∈ 𝓝 (s,z) :=
    prod_mem_nhds (mem_interior_iff_mem_nhds.mp hs) (c.openDom.mem_nhds hz)
  have hk (s) (hs : s ∈ S) : Kahler (om s) := hH s (interior_subset hs)
  have htest : TestFamily (n := n) S f :=
    fun s hs c _ z hz => (hf c).contDiffAt (hprod s hs c z hz)
  have hdens : SmoothDensities S om := by
    intro s hs c x hx
    have ha := (hom c).contDiffAt (hprod s hs c (realAxes n x) hx)
    have hcomp := ha.comp (s,x) (timeAxesSmooth (n := n) (s,x))
    have hrho := (densitySmooth (om s c (realAxes n x))).comp (s,x) hcomp
    exact hrho
  have hdata := (variationFromKahler T om u hH hom hu hmean hvel).2.2 t htT
  have v : FirstVariation om (u t) t := by
    refine ⟨hk t htS,hu t htT,?_,?_⟩
    · intro c z hz
      exact (hdata c z hz).2.2.1
    · intro c z hz
      exact (hdata c z hz).2.2.2.2.1
  let b : ∀ p : Y, Cutoff (n := n) p := fun p => Classical.choice (cutoff_exists (n := n) p)
  let U := fun p : Y => interior {y : Y | (b p).weight y = 1}
  have hU (p : Y) : p ∈ U p := mem_interior_iff_mem_nhds.mpr (b p).one
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_interior)
    (fun p _ => Set.mem_iUnion.mpr ⟨p,hU p⟩)
  apply finiteTransport v hS hk hdens b I f htest
  intro y hy
  obtain ⟨i,hiy⟩ := Set.mem_iUnion.mp (hI (Set.mem_univ y))
  obtain ⟨hi,hmem⟩ := Set.mem_iUnion.mp hiy
  exact (hy i hi (interior_subset hmem)).elim

end ComplexFiberBundle.Geometry.Mabuchi.ClassGeometry
end
