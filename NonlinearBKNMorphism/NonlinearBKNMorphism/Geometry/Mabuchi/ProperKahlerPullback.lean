import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerTensorCharts
import NonlinearBKNMorphism.Geometry.Mabuchi.CompactHolomorphicMetricTransporters

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
open NzLean.NonlinearHarmonicMetrics.CompactOpenMetricPairControl

namespace ComplexFiberBundle.Geometry.Mabuchi.ProperKahlerPullback

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u

/- Source: Harmonic maps to (H₀,g_{L²}), proof of Lemma 5.26, at the
appeal to Corro et al., Theorem 2.23. We use the compact holomorphic
metric transporter theorem for the projection to G. Keeping both members
of C in the compact product allows the pullback condition to be imposed
as a closed coordinate equation before projecting away its last member. -/

private lemma chartConvergence (Y : ComplexManifold.{u})
    {ι : Type*} {l : Filter ι} {F : ι → Diffeos Y} {f : Diffeos Y} :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    letI : TopologicalSpace (Diffeos Y) := ClosedAutomorphismSubgroupInDiff.smoothTopology Y
    Tendsto F l (𝓝 f) → ∀ p q x : Y.carrier,
      x ∈ (chartAt Y.model p).source → f.val x ∈ (chartAt Y.model q).source →
      (∀ᶠ i in l, (F i).val x ∈ (chartAt Y.model q).source) ∧
      Tendsto (fun i => chartAt Y.model q ((F i).val x)) l
        (𝓝 (chartAt Y.model q (f.val x))) ∧
      Tendsto (fun i => fderiv ℝ (inCharts Y p q (F i).val) (chartAt Y.model p x)) l
        (𝓝 (fderiv ℝ (inCharts Y p q f.val) (chartAt Y.model p x))) := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : TopologicalSpace (Diffeos Y) := ClosedAutomorphismSubgroupInDiff.smoothTopology Y
  refine fun hF p q x hp hq => ?_
  have hx : ({x} : Set Y.carrier) ⊆ (chartAt Y.model p).source :=
    Set.singleton_subset_iff.mpr hp
  have test {W : Type _} [TopologicalSpace W] (D : Diffeos Y → Y.carrier → W)
      (gen : ∀ B, ChartTest Y q {x} D B → B ∈ smoothGenerators Y) :
      (∀ᶠ i in l, (F i).val x ∈ (chartAt Y.model q).source) ∧
      Tendsto (fun i => D (F i) x) l (𝓝 (D f x)) := by
    have every (V : Set W) (ho : IsOpen V) (hm : D f x ∈ V) :
        ∀ᶠ i in l, (F i).val x ∈ (chartAt Y.model q).source ∧ D (F i) x ∈ V := by
      let B : Set (Diffeos Y) := {g | ∀ y ∈ ({x} : Set Y.carrier),
        g.val y ∈ (chartAt Y.model q).source ∧ D g y ∈ V}
      have hB : IsOpen B := TopologicalSpace.GenerateOpen.basic _ (gen B ⟨V,ho,rfl⟩)
      have hf : f ∈ B := by
        intro y hy
        have he : y = x := hy
        subst y
        exact ⟨hq,hm⟩
      have he : ∀ᶠ i in l, F i ∈ B := hF (hB.mem_nhds hf)
      exact he.mono fun i hi => hi x (Set.mem_singleton _)
    refine ⟨(every Set.univ isOpen_univ (Set.mem_univ _)).mono (fun _ h => h.1),?_⟩
    intro S hS
    exact (every (interior S) isOpen_interior (mem_interior_iff_mem_nhds.mpr hS)).mono
      fun _ h => interior_subset h.2
  have h₀ := test (fun g y => chartAt Y.model q (g.val y))
    (fun _ h => ⟨p,q,{x},isCompact_singleton,hx,Or.inr (Or.inl h)⟩)
  have h₁ := test (fun g y => fderiv ℝ (inCharts Y p q g.val) (chartAt Y.model p y))
    (fun _ h => ⟨p,q,{x},isCompact_singleton,hx,Or.inl h⟩)
  exact ⟨h₀.1,h₀.2,h₁.2⟩

private lemma movingMetric {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [TopologicalSpace X] [ChartedSpace E X]
    {ι : Type*} {l : Filter ι} (p : X)
    {H : ι → SmoothMetric E X} {h : SmoothMetric E X}
    {z a b : ι → E} {x u v : E} (hx : x ∈ (chartAt E p).target)
    (hH : Tendsto H l (𝓝 h)) (hz : Tendsto z l (𝓝 x))
    (ha : Tendsto a l (𝓝 u)) (hb : Tendsto b l (𝓝 v)) :
    Tendsto (fun i => (H i).form p (z i) (a i) (b i)) l (𝓝 (h.form p x u v)) := by
  intro S hS
  have hv : interior S ∈ 𝓝 (testValue h p (x,u,v)) :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hS)
  have he : testValue h p ⁻¹' interior S ∈ 𝓝 (x,u,v) :=
    (h.smooth p x hx u v).continuousAt.tendsto hv
  have ht : {t : E × E × E | t.1 ∈ (chartAt E p).target} ∈ 𝓝 (x,u,v) :=
    (continuous_fst.tendsto (x,u,v)) ((chartAt E p).open_target.mem_nhds hx)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem ht he)
  let L := closedBall (x,u,v) (r/2)
  have hL : L ⊆ ball (x,u,v) r := closedBall_subset_ball (half_lt_self hr)
  let A : Set (SmoothMetric E X) := {k | MapsTo (testValue k p) L (interior S)}
  have hbasic : A ∈ smoothSubbasis (E := E) (X := X) := by
    refine ⟨p,L,isCompact_closedBall _ _,?_,Or.inl ⟨interior S,isOpen_interior,rfl⟩⟩
    intro t hmem
    exact (hs (hL hmem)).1
  have hA : IsOpen A := TopologicalSpace.GenerateOpen.basic _ hbasic
  have hh : h ∈ A := by
    intro t hmem
    exact (hs (hL hmem)).2
  have hH' : ∀ᶠ i in l, H i ∈ A := hH (hA.mem_nhds hh)
  have htend : Tendsto (fun i => (z i,a i,b i)) l (𝓝 (x,u,v)) :=
    hz.prodMk_nhds (ha.prodMk_nhds hb)
  have hL' : ∀ᶠ i in l, (z i,a i,b i) ∈ L :=
    htend (closedBall_mem_nhds _ (half_pos hr))
  change ∀ᶠ i in l, (H i).form p (z i) (a i) (b i) ∈ S
  filter_upwards [hH',hL'] with i hi hmem
  exact interior_subset (hi hmem)

/-- The pullback equation is closed for the smooth diffeomorphism
topology and any continuously parameterized family of smooth metrics. -/
private lemma closedRelation (Y : ComplexManifold.{u}) [ProperSpace Y.model]
    (G : Subgroup (Diffeos Y)) {W : Type*} [TopologicalSpace W] :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    letI : TopologicalSpace (Diffeos Y) := ClosedAutomorphismSubgroupInDiff.smoothTopology Y
    ∀ m : W → SmoothMetric Y.model Y.carrier, Continuous m →
      IsClosed {t : ↥G × W × W | PullsBack (m t.2.1) (m t.2.2) t.1.val.val} := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : TopologicalSpace (Diffeos Y) := ClosedAutomorphismSubgroupInDiff.smoothTopology Y
  refine fun m hm => ?_
  let S : Set (↥G × W × W) :=
    {t | PullsBack (m t.2.1) (m t.2.2) t.1.val.val}
  change IsClosed S
  refine isClosed_of_closure_subset ?_
  intro t ht
  let l := 𝓝[S] t
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht
  have hin : ∀ᶠ s in l, s ∈ S := self_mem_nhdsWithin
  have hg : Tendsto (fun s : ↥G × W × W => s.1.val) l (𝓝 t.1.val) := by
    have hc : Continuous (fun s : ↥G × W × W => s.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact hc.continuousAt.continuousWithinAt
  have hh : Tendsto (fun s : ↥G × W × W => m s.2.1) l (𝓝 (m t.2.1)) :=
    (hm.comp (continuous_fst.comp continuous_snd)).continuousAt.continuousWithinAt
  have hk : Tendsto (fun s : ↥G × W × W => m s.2.2) l (𝓝 (m t.2.2)) :=
    (hm.comp (continuous_snd.comp continuous_snd)).continuousAt.continuousWithinAt
  change PullsBack (m t.2.1) (m t.2.2) t.1.val.val
  intro p q z hz hq
  obtain ⟨x,hx,rfl⟩ : ∃ x ∈ (chartAt Y.model p).source, chartAt Y.model p x = z :=
    ⟨_,(chartAt Y.model p).map_target hz,(chartAt Y.model p).right_inv hz⟩
  rw [(chartAt Y.model p).left_inv hx] at hq
  refine fun a b => ?_
  obtain ⟨hsrc,h₀,h₁⟩ := chartConvergence Y hg p q x hx hq
  have hcoord : Tendsto (fun s : ↥G × W × W =>
      inCharts Y p q s.1.val.val (chartAt Y.model p x)) l
      (𝓝 (inCharts Y p q t.1.val.val (chartAt Y.model p x))) := by
    simpa only [inCharts,(chartAt Y.model p).left_inv hx] using h₀
  have hvalid : inCharts Y p q t.1.val.val (chartAt Y.model p x) ∈
      (chartAt Y.model q).target := by
    unfold inCharts
    rw [(chartAt Y.model p).left_inv hx]
    exact (chartAt Y.model q).map_source hq
  have heval (v : Y.model) : Continuous (fun D : Y.model →L[ℝ] Y.model => D v) := by
    have hid : ContDiff ℝ ∞ (fun D : Y.model →L[ℝ] Y.model => D) := contDiff_id
    have hv : ContDiff ℝ ∞ (fun _ : Y.model →L[ℝ] Y.model => v) := contDiff_const
    exact (hid.clm_apply hv).continuous
  have ha := ((heval a).tendsto _).comp h₁
  have hb := ((heval b).tendsto _).comp h₁
  have hleft := movingMetric q hvalid hh hcoord ha hb
  have hright : Tendsto (fun s : ↥G × W × W =>
      (m s.2.2).form p (chartAt Y.model p x) a b) l
      (𝓝 ((m t.2.2).form p (chartAt Y.model p x) a b)) :=
    movingMetric p hz hk tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  refine tendsto_nhds_unique hleft (hright.congr' ?_)
  filter_upwards [hin,hsrc] with s hs hs'
  have hq' : s.1.val.val ((chartAt Y.model p).symm (chartAt Y.model p x)) ∈
      (chartAt Y.model q).source := by
    rw [(chartAt Y.model p).left_inv hx]
    exact hs'
  change PullsBack (m s.2.1) (m s.2.2) s.1.val.val at hs
  exact (hs p q (chartAt Y.model p x) hz hq' a b).symm

/-- Compactness of the inverse image of a compact set of pairs of
represented Kähler forms under (g,ω) ↦ (ω,g*ω). The existentially
specified second member of C expresses pullback directly as equality of
two-forms, independently of a choice of normalized potential. -/
theorem isCompact_pullbackPairs (Y : ComplexManifold.{u}) [CompactSpace Y.carrier]
    (G : Subgroup (Diffeos Y))
    (hsub : (G : Set (Diffeos Y)) ⊆ autZero Y)
    (hclosed : letI : TopologicalSpace (Diffeos Y) :=
                 ClosedAutomorphismSubgroupInDiff.smoothTopology Y
               IsClosed ((Subtype.val : ↥(autZero Y) → Diffeos Y) ⁻¹'
                 (G : Set (Diffeos Y)))) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    letI : TopologicalSpace (Diffeos Y) := ClosedAutomorphismSubgroupInDiff.smoothTopology Y
    ∀ (w0 : Y.carrier → Bil Y.model), IsKahler w0 →
      letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
      ∀ C : Set (↥(H0 w0) × ↥(H0 w0)), IsCompact C →
        IsCompact {p : ↥G × ↥(H0 w0) |
          ∃ k : ↥(H0 w0), (p.2,k) ∈ C ∧ k.val = pullTwo p.2.val p.1.val.val} := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : TopologicalSpace (Diffeos Y) := ClosedAutomorphismSubgroupInDiff.smoothTopology Y
  letI : IsScalarTower ℝ ℂ Y.model := by
    constructor
    intro a b v
    rw [Algebra.smul_def a b]
    exact mul_smul (algebraMap ℝ ℂ a) b v
  letI : FiniteDimensional ℝ Y.model := FiniteDimensional.trans ℝ ℂ Y.model
  letI : ProperSpace Y.model := FiniteDimensional.proper ℝ Y.model
  letI : IsManifold 𝓘(ℂ,Y.model) ⊤ Y.carrier := Y.smoothAtlas
  refine fun w0 _hw => ?_
  letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
  refine fun C hC => ?_
  let H := ↥(H0 w0)
  let M := SmoothMetric Y.model Y.carrier
  let m : H → M := fun w => KahlerTensorCharts.metricOf w
  have hm : Continuous m := KahlerTensorCharts.continuous_metricOf w0
  have hhol (g : ↥G) : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
      (fun x : Y.carrier => g.val.val x) := by
    have ha : g.val ∈ automorphisms Y := by
      obtain ⟨f,_,hf⟩ := hsub g.property
      rw [← hf]
      exact f.property
    exact ha.1
  let K : Set (M × M) := (fun p : H × H => (m p.1,m p.2)) '' C
  have hK : IsCompact K :=
    hC.image ((hm.comp continuous_fst).prodMk (hm.comp continuous_snd))
  let B : Set (↥G) := {g | ∃ h k : M, (h,k) ∈ K ∧ PullsBack h k g.val.val}
  have hB : IsCompact B :=
    CompactHolomorphicMetricTransporters.isCompact_transporters Y G hsub hclosed K hK
  let S : Set (↥G × H × H) :=
    {t | PullsBack (m t.2.1) (m t.2.2) t.1.val.val}
  have hS : IsClosed S := closedRelation Y G m hm
  let q : ↥G × H × H → ↥G × H := fun t => (t.1,t.2.1)
  have hq : Continuous q := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hc : IsCompact (q '' ((B ×ˢ C) ∩ S)) :=
    ((hB.prod hC).inter_right hS).image hq
  have he : q '' ((B ×ˢ C) ∩ S) =
      {p : ↥G × H | ∃ k : H, (p.2,k) ∈ C ∧ k.val = pullTwo p.2.val p.1.val.val} := by
    ext p
    constructor
    · rintro ⟨⟨g,w,k⟩,⟨⟨_,hk⟩,ht⟩,rfl⟩
      exact ⟨k,hk,(KahlerTensorCharts.pullsBack_iff w k (hhol g)).mp ht⟩
    · rintro ⟨k,hk,hval⟩
      have ht : PullsBack (m p.2) (m k) p.1.val.val :=
        (KahlerTensorCharts.pullsBack_iff p.2 k (hhol p.1)).mpr hval
      have hg : p.1 ∈ B := ⟨m p.2,m k,⟨(p.2,k),hk,rfl⟩,ht⟩
      exact ⟨(p.1,p.2,k),⟨⟨hg,hk⟩,ht⟩,rfl⟩
  rw [he] at hc
  exact hc

end ComplexFiberBundle.Geometry.Mabuchi.ProperKahlerPullback

end
