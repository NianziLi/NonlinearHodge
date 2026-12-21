import Mathlib
import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerIntegralTransport
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open Set Metric NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open scoped Manifold
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [T2Space Y] [CompactSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

omit [T2Space Y] [CompactSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private lemma changeSmooth (c d : Patch n Y) (hsc : SmoothPatch c) (hsd : SmoothPatch d)
    {z : Coord n} (hz : z ∈ c.dom) (hy : c.param z ∈ chartSet d) :
    ContDiffAt ℝ ∞ (changeParam c d) z := by
  have ha : ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ (changeParam c d) z :=
    (hsd.2.contMDiffAt (d.openImage.mem_nhds hy)).comp z
      (hsc.1.contMDiffAt (c.openDom.mem_nhds hz))
  have hc : ContDiffAt ℂ ∞ (changeParam c d) z := contMDiffAt_iff_contDiffAt.mp ha
  exact hc.restrict_scalars ℝ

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

omit [CompactSpace Y] in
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
      rw [ite_eq_left hm]
      have hn : invR c y ∉ K := fun h => hy ⟨_,h,param_inv c hm⟩
      have hdist : r < dist (invR c y) x := lt_of_not_ge (fun h => hn (mem_closedBall.mpr h))
      exact b.zero_of_le_dist hdist.le
    · exact ite_eq_right hm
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
      exact ite_eq_left ha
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
    rw [ite_eq_left hy']
    exact b.one_of_mem_closedBall hb'


omit [T2Space Y] [CompactSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private theorem restricted_smooth (c : Patch n Y) (K : Set (RealCoord n)) (hk : IsCompact K)
    (hi : K ⊆ realDom c) (w : Y → ℝ)
    (hw : ∀ y ∉ paramR c '' K, w y = 0)
    (hs : ∀ z ∈ c.dom, ContDiffAt ℝ ∞ (w ∘ c.param) z) :
    ContDiff ℝ ∞ (c.dom.indicator (w ∘ c.param)) ∧
    HasCompactSupport (c.dom.indicator (w ∘ c.param)) ∧
    tsupport (c.dom.indicator (w ∘ c.param)) ⊆ c.dom := by
  let L := realAxes n '' K
  have hl : IsCompact L := hk.image (realAxes n).continuous
  have hsL : L ⊆ c.dom := by
    rintro z ⟨x,hx,rfl⟩
    exact hi hx
  have hsub : tsupport (c.dom.indicator (w ∘ c.param)) ⊆ L := by
    apply closure_minimal _ hl.isClosed
    intro z hz
    by_cases hm : z ∈ c.dom
    · have hy : c.param z ∈ paramR c '' K := by
        by_contra h
        apply hz
        rw [Set.indicator_of_mem hm, Function.comp_apply, hw _ h]
      obtain ⟨x,hx,he⟩ := hy
      obtain ⟨r,hr⟩ := c.inverse
      have hh : realAxes n x = z := by
        rw [← (hr (realAxes n x) (hi hx)).1]
        change r (paramR c x) = z
        rw [he, (hr z hm).1]
      exact ⟨x,hx,hh⟩
    · exact (hz (Set.indicator_of_notMem hm _)).elim
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hl.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans hsL⟩
  intro z
  by_cases hz : z ∈ c.dom
  · apply (hs z hz).congr_of_eventuallyEq
    filter_upwards [c.openDom.mem_nhds hz] with t ht
    exact Set.indicator_of_mem ht _
  · have ht : z ∉ L := fun h => hz (hsL h)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hl.isClosed.isOpen_compl.mem_nhds ht] with t h
    exact image_eq_zero_of_notMem_tsupport (fun hh => h (hsub hh))

/-- Finite smooth partition in holomorphic coordinates with compactly
supported zero extensions and the differentiated partition equation. -/
structure AtlasPartition (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] where
  points : Finset Y
  chart : points → Patch n Y
  smooth_chart : ∀ p, SmoothPatch (chart p)
  weight : points → Y → ℝ
  nonneg : ∀ p y, 0 ≤ weight p y
  supp : ∀ p y, y ∉ chartSet (chart p) → weight p y = 0
  partition : ∀ y, ∑ p, weight p y = 1
  smooth : ∀ p (d : Patch n Y), SmoothPatch d → ContDiffOn ℝ ∞ (weight p ∘ d.param) d.dom
  local_spec : ∀ p,
    let c := chart p
    let χ := c.dom.indicator (weight p ∘ c.param)
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ c.dom
  derivative : ∀ (d : Patch n Y), SmoothPatch d → ∀ z ∈ d.dom, ∀ v : Coord n,
    ∑ p, fderiv ℝ (weight p ∘ d.param) z v = 0

theorem finiteAtlasPartition (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] [T2Space Y] [CompactSpace Y]
    [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] :
    Nonempty (AtlasPartition n Y) := by
  classical
  let b : ∀ p : Y, Cutoff (n := n) p := fun p => Classical.choice (cutoff_exists (n := n) p)
  let U := fun p : Y => interior {y : Y | (b p).weight y = 1}
  have hU (p : Y) : p ∈ U p := mem_interior_iff_mem_nhds.mpr (b p).one
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_interior)
    (fun p _ => Set.mem_iUnion.mpr ⟨p,hU p⟩)
  let G := fun y => ∑ p : I, (b p.val).weight y ^ 2
  have hg (y : Y) : 0 < G y := by
    obtain ⟨i,hiy⟩ := Set.mem_iUnion.mp (hI (Set.mem_univ y))
    obtain ⟨hi,hmem⟩ := Set.mem_iUnion.mp hiy
    have he : (b i).weight y = 1 := interior_subset hmem
    refine Finset.sum_pos' (fun p _ => sq_nonneg _) ?_
    exact ⟨⟨i,hi⟩,Finset.mem_univ _, by simp [he]⟩
  let w := fun p : I => fun y => (b p.val).weight y ^ 2 / G y
  have hs (p : I) (d : Patch n Y) (hd : SmoothPatch d) (z : Coord n) (hz : z ∈ d.dom) :
      ContDiffAt ℝ ∞ (w p ∘ d.param) z := by
    have hsm (i : I) := ((b i.val).smooth d hd z hz).pow 2
    exact (hsm p).div (ContDiffAt.sum (s := Finset.univ) (fun i _ => hsm i)) (hg _).ne'
  have ht (y : Y) : ∑ p, w p y = 1 := by
    unfold w
    rw [← Finset.sum_div]
    exact div_self (hg y).ne'
  have hzero (p : I) (y : Y) (hy : y ∉ paramR (b p.val).chart '' (b p.val).K) :
      w p y = 0 := by simp [w, (b p.val).supported y hy]
  refine ⟨⟨I,fun p => (b p.val).chart,fun p => (b p.val).regular,w,
    fun p y => div_nonneg (sq_nonneg _) (hg y).le,?_,ht,?_,?_,?_⟩⟩
  · intro p y hy
    apply hzero
    rintro ⟨x,hx,rfl⟩
    exact hy (param_mem _ ((b p.val).inside hx))
  · exact fun p d hd z hz => (hs p d hd z hz).contDiffWithinAt
  · intro p
    exact restricted_smooth _ _ (b p.val).compact (b p.val).inside _ (hzero p)
      (hs p _ (b p.val).regular)
  · intro d hd z hz v
    have he : (fun x => ∑ p, (w p ∘ d.param) x) = fun _ => (1 : ℝ) :=
      funext fun x => ht (d.param x)
    have hh := fderiv_fun_sum (A := fun p => w p ∘ d.param) (u := Finset.univ)
      (fun p _ => (hs p d hd z hz).differentiableAt (by simp))
    rw [he] at hh
    have h1 := congrArg (fun l : Coord n →L[ℝ] ℝ => l v) hh
    simpa [sum_apply] using h1.symm

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive

end
