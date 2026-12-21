import NonlinearBKNMorphism.Geometry.Mabuchi.CompactOpenMetricPairControl
import NonlinearBKNMorphism.Geometry.Mabuchi.HolomorphicChartLimits

/-!
Li–Sheng, arXiv:2602.13838v3, proof of Lemma 5.26, line 2205.

The compact-open containment theorem supplies a compact set of pairs
of maps and inverses. We lift limits of these pairs to diffeomorphisms
and use closedness of the subgroup in the smooth topology. Keeping the
metric witnesses in the same compactness argument makes it possible to
pass the pullback equation to the limit in every chart. Projection then
gives precisely the transporters of the compact set of metric pairs.
-/

noncomputable section

open Set Filter Metric Topology
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
open NzLean.NonlinearHarmonicMetrics.CompactOpenMetricPairControl
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicJetLimits
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicChartLimits

namespace ComplexFiberBundle.Geometry.Mabuchi.CompactHolomorphicMetricTransporters

set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u w

/-- A compact containing set suffices when every limit of the image
along a filter supported on the source set lifts to a limit there. -/
private lemma compactByLifting {X : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z]
    {B : Set X} {K : Set Z} (hK : IsCompact K) (T : X → Z)
    (hmap : MapsTo T B K)
    (lift : ∀ (l : Filter X), l.NeBot → B ∈ l → ∀ z ∈ K,
      Tendsto T l (𝓝 z) → ∃ x ∈ B, Tendsto id l (𝓝 x)) :
    IsCompact B := by
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro u hu
  have hu' : B ∈ (u : Filter X) := by
    simpa only [le_principal_iff] using hu
  have hm : K ∈ (u.map T : Filter Z) := by
    change T ⁻¹' K ∈ (u : Filter X)
    exact mem_of_superset hu' hmap
  obtain ⟨z,hz,hlim⟩ := isCompact_iff_ultrafilter_le_nhds.mp hK (u.map T)
    (by simpa only [le_principal_iff] using hm)
  obtain ⟨x,hx,hxlim⟩ := lift (u : Filter X) (by infer_instance) hu' z hz hlim
  refine ⟨x,hx,?_⟩
  simpa only [Filter.Tendsto,Filter.map_id] using hxlim

/-- The order-zero compact chart tests give continuity of metric
evaluation with moving base point and two moving tangent vectors. -/
private lemma movingMetricValue {I : Type*} {E : Type*} {X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [TopologicalSpace X] [ChartedSpace E X]
    {l : Filter I} {H : I → SmoothMetric E X} {h : SmoothMetric E X}
    {z a b : I → E} {x u v : E}
    (hH : Tendsto H l (𝓝 h)) (p : X) (hx : x ∈ (chartAt E p).target)
    (hz : Tendsto z l (𝓝 x)) (ha : Tendsto a l (𝓝 u)) (hb : Tendsto b l (𝓝 v)) :
    Tendsto (fun i => (H i).form p (z i) (a i) (b i)) l
      (𝓝 (h.form p x u v)) := by
  intro S hS
  let value : SmoothMetric E X → E × E × E → ℝ :=
    fun k t => k.form p t.1 t.2.1 t.2.2
  have ho : interior S ∈ 𝓝 (value h (x,u,v)) :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hS)
  have he : value h ⁻¹' interior S ∈ 𝓝 (x,u,v) :=
    (h.smooth p x hx u v).continuousAt.tendsto ho
  have ht : {t : E × E × E | t.1 ∈ (chartAt E p).target} ∈ 𝓝 (x,u,v) :=
    (continuous_fst.tendsto (x,u,v)) ((chartAt E p).open_target.mem_nhds hx)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht he)
  let L := closedBall (x,u,v) (r / 2)
  have hL : L ⊆ ball (x,u,v) r := closedBall_subset_ball (half_lt_self hr)
  let A : Set (SmoothMetric E X) := {k | MapsTo (value k) L (interior S)}
  have hbasic : A ∈ smoothSubbasis (E := E) (X := X) := by
    refine ⟨p,L,isCompact_closedBall _ _,?_,Or.inl ⟨interior S,isOpen_interior,rfl⟩⟩
    intro t hmem
    exact (hsub (hL hmem)).1
  have hA : IsOpen A := TopologicalSpace.GenerateOpen.basic _ hbasic
  have hh : h ∈ A := by
    intro t hmem
    exact (hsub (hL hmem)).2
  have hH' : ∀ᶠ i in l, H i ∈ A := hH (hA.mem_nhds hh)
  have hxyz : Tendsto (fun i => (z i,a i,b i)) l (𝓝 (x,u,v)) :=
    nhdsPair hz (nhdsPair ha hb)
  have hL' : ∀ᶠ i in l, (z i,a i,b i) ∈ L :=
    hxyz (closedBall_mem_nhds _ (half_pos hr))
  change ∀ᶠ i in l, (H i).form p (z i) (a i) (b i) ∈ S
  filter_upwards [hH',hL'] with i hi hmem
  exact interior_subset (hi hmem)

/-- Closedness of the coordinate pullback equation for the full
Riemannian metric space of CompactOpenMetricPairControl. -/
private lemma pullbackLimit (Y : ComplexManifold.{u}) [CompactSpace Y.carrier]
    {I : Type w} {l : Filter I} [l.NeBot]
    {G : I → C(Y.carrier,Y.carrier)} {g : C(Y.carrier,Y.carrier)}
    (hG : Tendsto G l (𝓝 g))
    (hhol : ∀ i, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (G i)) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    ∀ {H K : I → SmoothMetric Y.model Y.carrier}
      {h k : SmoothMetric Y.model Y.carrier},
      Tendsto H l (𝓝 h) → Tendsto K l (𝓝 k) →
      (∀ᶠ i in l, PullsBack (H i) (K i) (G i)) → PullsBack h k g := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : FiniteDimensional ℝ Y.model := realFinite Y.model
  letI : ProperSpace Y.model := FiniteDimensional.proper ℝ Y.model
  refine fun {H} {K} {h} {k} hH hK hp => ?_
  intro p q z hz hq
  refine fun a b => ?_
  let w := (chartAt Y.model p).symm z
  let c := chartAt Y.model q
  let D : C(Y.carrier,Y.carrier) → Y.model →L[ℝ] Y.model :=
    fun f => fderiv ℝ (inCharts Y p q f) z
  have he : Tendsto (fun i => G i w) l (𝓝 (g w)) :=
    varyingEvaluation hG tendsto_const_nhds
  have hout : ∀ᶠ i in l, G i w ∈ c.source := he (c.open_source.mem_nhds hq)
  have hval : Tendsto (fun i => c (G i w)) l (𝓝 (c (g w))) :=
    (c.continuousOn.continuousAt (c.open_source.mem_nhds hq)).tendsto.comp he
  have hD : Tendsto (fun i => D (G i)) l (𝓝 (D g)) :=
    (chartJets Y hG hhol p q z hz hq).2.1.comp
      (filterPair tendsto_id tendsto_const_nhds)
  have hleft := movingMetricValue hH q (c.map_source hq) hval
    (onVector hD a) (onVector hD b)
  have hright : Tendsto (fun i => (K i).form p z a b) l (𝓝 (k.form p z a b)) :=
    movingMetricValue hK p hz tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  refine tendsto_nhds_unique (hleft.congr' ?_) hright
  filter_upwards [hp,hout] with i hi hiq
  exact hi p q z hz hiq a b

/-- For a closed subgroup of Aut₀(Y), the transformations carrying a
metric to a second metric in a prescribed compact set form a compact
subset of the subgroup with its smooth subspace topology.
The predicate PullsBack h k g expresses k = g* h in all chart pairs. -/
theorem isCompact_transporters (Y : ComplexManifold.{u})
    [CompactSpace Y.carrier]
    (G : Subgroup (Diffeos Y))
    (hsub : (G : Set (Diffeos Y)) ⊆ autZero Y)
    (hclosed : letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
               IsClosed ((Subtype.val : ↥(autZero Y) → Diffeos Y) ⁻¹'
                 (G : Set (Diffeos Y)))) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
    ∀ K : Set (SmoothMetric Y.model Y.carrier × SmoothMetric Y.model Y.carrier),
      IsCompact K → IsCompact {g : ↥G |
        ∃ h k : SmoothMetric Y.model Y.carrier,
          (h,k) ∈ K ∧ PullsBack h k g.val.val} := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
  refine fun K hK => ?_
  have hfd : FiniteDimensional ℝ Y.model := realFinite Y.model
  have hc : IsClosed (G : Set (Diffeos Y)) := isClosed_in_diff Y G hsub hclosed
  have haut (a : ↥G) : a.val ∈ automorphisms Y := by
    obtain ⟨f,_,hf⟩ := hsub a.property
    rw [← hf]
    exact f.property
  let M := SmoothMetric Y.model Y.carrier
  let R := ↥G × M × M
  let B : Set R := {t | t.2 ∈ K ∧ PullsBack t.2.1 t.2.2 t.1.val.val}
  let F : R → C(Y.carrier,Y.carrier) :=
    fun t => ⟨t.1.val.val,(haut t.1).1.continuous⟩
  let V : R → C(Y.carrier,Y.carrier) :=
    fun t => ⟨t.1.val.val.symm,(haut t.1).2.continuous⟩
  have hF : ∀ t, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (F t) :=
    fun t => (haut t.1).1
  have hV : ∀ t, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (V t) :=
    fun t => (haut t.1).2
  let T : R → (C(Y.carrier,Y.carrier) × C(Y.carrier,Y.carrier)) × (M × M) :=
    fun t => ((F t,V t),t.2)
  have hA := compactClosurePullbackPairs Y hfd K hK
  have hB : IsCompact B := by
    refine compactByLifting (hA.prod hK) T ?_ ?_
    · intro t ht
      refine ⟨subset_closure ?_,ht.1⟩
      exact ⟨t.1.val,fun _ => rfl,fun _ => rfl,t.2.1,t.2.2,ht.1,ht.2⟩
    · intro l hne hl z hz hlim
      letI : l.NeBot := hne
      rcases z with ⟨⟨u,v⟩,h,k⟩
      have huv : Tendsto (fun t : R => (F t,V t)) l (𝓝 (u,v)) :=
        (continuous_fst.tendsto ((u,v),(h,k))).comp hlim
      have hm : Tendsto (fun t : R => t.2) l (𝓝 (h,k)) :=
        (continuous_snd.tendsto ((u,v),(h,k))).comp hlim
      have hu : Tendsto F l (𝓝 u) := (continuous_fst.tendsto (u,v)).comp huv
      have hv : Tendsto V l (𝓝 v) := (continuous_snd.tendsto (u,v)).comp huv
      have hh : Tendsto (fun t : R => t.2.1) l (𝓝 h) :=
        (continuous_fst.tendsto (h,k)).comp hm
      have hk : Tendsto (fun t : R => t.2.2) l (𝓝 k) :=
        (continuous_snd.tendsto (h,k)).comp hm
      let e : Equiv.Perm Y.carrier :=
        { toFun := u
          invFun := v
          left_inv := inverseLimit hv hu (fun t x => t.1.val.val.symm_apply_apply x)
          right_inv := inverseLimit hu hv (fun t x => t.1.val.val.apply_symm_apply x) }
      let d : Diffeos Y := ⟨e,by
        change ContMDiff 𝓘(ℝ,Y.model) 𝓘(ℝ,Y.model) ∞ (fun x => u x) ∧
          ContMDiff 𝓘(ℝ,Y.model) 𝓘(ℝ,Y.model) ∞ (fun x => v x)
        exact ⟨smoothLimit Y hu hF,smoothLimit Y hv hV⟩⟩
      have hd : Tendsto (fun t : R => t.1.val) l (𝓝 d) :=
        smoothTendsto Y (fun t : R => t.1.val) d hF u.continuous hu
      have hdG : d ∈ G := hc.mem_of_tendsto hd
        (Eventually.of_forall fun t => t.1.property)
      let a : ↥G := ⟨d,hdG⟩
      have ha : Tendsto (fun t : R => t.1) l (𝓝 a) :=
        tendsto_subtype_rng.mpr hd
      have hp : PullsBack h k u := by
        refine pullbackLimit Y hu hF hh hk ?_
        filter_upwards [hl] with t ht
        exact ht.2
      refine ⟨(a,h,k),⟨hz.2,hp⟩,?_⟩
      exact nhdsPair ha hm
  have himage : Prod.fst '' B =
      {a : ↥G | ∃ h k : M, (h,k) ∈ K ∧ PullsBack h k a.val.val} := by
    apply Set.ext
    intro a
    constructor
    · rintro ⟨⟨b,h,k⟩,hb,he⟩
      change b = a at he
      subst b
      exact ⟨h,k,hb.1,hb.2⟩
    · rintro ⟨h,k,hmem,hp⟩
      exact ⟨(a,h,k),⟨hmem,hp⟩,rfl⟩
  rw [← himage]
  exact hB.image continuous_fst

end ComplexFiberBundle.Geometry.Mabuchi.CompactHolomorphicMetricTransporters

end