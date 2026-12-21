import NonlinearBKNMorphism.Geometry.Mabuchi.OrbitSmoothQuotient

/-! Compactness of the stabilizer of a fixed Kähler form.
We use the compact-open convergence estimates of Lemma 5.26 for a
constant source and target tensor. No choice of a cubical cocycle for
the form or a smooth structure on the acting group is needed. -/

noncomputable section
open Set Filter Metric TopologicalSpace
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Orbit

open OrbitLimits OrbitCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace FixedMetric
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y]

/- The private first-exit estimates from OrbitMetricControl are
reproduced here to apply them to forms without a chosen period witness. -/
private theorem localBound (A B : Bilinear n)
    (hA : ∀ v : Coord n, v ≠ 0 → 0 < A v (Complex.I • v)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p in 𝓝 (A,B), ∀ D : Coord n →L[ℝ] Coord n,
      (∀ v, p.1 (D v) (Complex.I • D v) = p.2 v (Complex.I • v)) → ‖D‖ ≤ M := by
  let S := sphere (0 : Coord n) 1
  have hk : IsCompact (S ×ˢ S) := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have ht : ∀ᶠ p in 𝓝 ((0 : ℝ),A,B), ∀ v ∈ S ×ˢ S,
      p.1^2 * p.2.2 v.1 (Complex.I • v.1) < p.2.1 v.2 (Complex.I • v.2) := by
    apply tube hk
    intro v hv
    have hn : v.2 ≠ 0 := by
      have he : ‖v.2‖ = 1 := by
        simpa only [S,mem_sphere,dist_zero_right] using hv.2
      exact norm_ne_zero_iff.mp (he ▸ one_ne_zero)
    have h1 : Continuous (fun q : (ℝ × Bilinear n × Bilinear n) × (Coord n × Coord n) =>
        q.1.1^2 * q.1.2.2 q.2.1 (Complex.I • q.2.1)) := by fun_prop
    have h2 : Continuous (fun q : (ℝ × Bilinear n × Bilinear n) × (Coord n × Coord n) =>
        q.1.2.1 q.2.2 (Complex.I • q.2.2)) := by fun_prop
    rw [← nhds_prod_eq]
    apply (isOpen_lt h1 h2).mem_nhds
    change (0 : ℝ)^2 * B v.1 (Complex.I • v.1) < A v.2 (Complex.I • v.2)
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul] using hA v.2 hn
  rw [nhds_prod_eq] at ht
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp ht
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r⁻¹,inv_pos.mpr hr,?_⟩
  filter_upwards [hV] with p hp D hD
  apply opBound D (inv_pos.mpr hr).le
  intro v hv
  by_contra! hb
  have hn := (inv_pos.mpr hr).trans hb
  let t := ‖D v‖⁻¹
  have ht0 : 0 < t := inv_pos.mpr hn
  have htr : t < r := (inv_lt_comm₀ hn hr).mpr hb
  have htu : t ∈ U := by
    apply hr'
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht0]
    exact htr
  have hv' : v ∈ S := by
    simpa only [S,mem_sphere,dist_zero_right] using hv
  have hw : t • D v ∈ S := by
    change _ ∈ sphere (0 : Coord n) 1
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht0]
    exact inv_mul_cancel₀ hn.ne'
  have he := hUV (show (t,p) ∈ U ×ˢ V from ⟨htu,hp⟩) (v,t • D v) ⟨hv',hw⟩
  change t^2 * p.2 v (Complex.I • v) < p.1 (t • D v) (Complex.I • (t • D v)) at he
  rw [smul_comm Complex.I t (D v),map_smul p.1 t (D v),
    smul_apply,map_smul (p.1 (D v)) t (Complex.I • D v),
    smul_eq_mul,smul_eq_mul,hD v,pow_two,mul_assoc] at he
  exact lt_irrefl _ he

omit [BorelSpace Y] in
private theorem stay [T2Space Y] (a : Bihol n Y) (c d : Patch n Y)
    (x y : Coord n) {r s M : ℝ} (_hr : 0 < r) (hs : 0 < s) (hM : 0 < M)
    (hc : closedBall x r ⊆ c.dom) (hd : closedBall y s ⊆ d.dom)
    (hsize : M*r < s/4)
    (hstart : a.e (c.param x) ∈ d.param '' ball y (s/4))
    (hder : ∀ u ∈ closedBall x r, a.e (c.param u) ∈ d.param '' ball y s →
      ‖fderiv ℝ (expression a.e c d) u‖ ≤ M) :
    ∀ u ∈ closedBall x r, a.e (c.param u) ∈ d.param '' ball y s := by
  let f (u : Coord n) := a.e (c.param u)
  let W := d.param '' ball y s
  let K := closedBall x r
  let Bad := K ∩ f ⁻¹' Wᶜ
  have hW : IsOpen W := openPatchImage d isOpen_ball
    (fun _ hu => hd (ball_subset_closedBall hu))
  have hf (u) (hu : u ∈ K) : ContinuousAt f u :=
    a.e.continuous.continuousAt.comp (c.hol u (hc hu)).continuousAt
  have hbad : IsClosed Bad := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    by_cases hk : u ∈ K
    · have hw : f u ∈ W := by
        by_contra hn
        exact hu ⟨hk,hn⟩
      have hpre : f ⁻¹' W ∈ 𝓝 u := hf u hk (hW.mem_nhds hw)
      exact mem_of_superset hpre (fun _ h h' => h'.2 h)
    · have hk' : IsClosed K := isClosed_closedBall
      exact mem_of_superset (hk'.isOpen_compl.mem_nhds hk) (fun _ h h' => h h'.1)
  have hbk : IsCompact Bad := (isCompact_closedBall x r).of_isClosed_subset
    hbad Set.inter_subset_left
  obtain ⟨z,hz,he⟩ := hstart
  have hz' := mem_ball.mp hz
  have hzdom := hd (mem_closedBall.mpr (show dist z y ≤ s by linarith))
  have hxW : f x ∈ W := ⟨z,mem_ball.mpr (by linarith),he⟩
  have hcenter : dist (expression a.e c d x) y < s/4 := by
    change dist (back d (a.e (c.param x))) y < s/4
    rw [← he,back_left d hzdom]
    exact hz'
  intro u hu
  by_contra hn
  have hne : Bad.Nonempty := ⟨u,hu,hn⟩
  obtain ⟨b,hb,hmin⟩ := hbk.exists_isMinOn hne
    (show ContinuousOn (fun z => dist z x) Bad from
      (continuous_id.dist continuous_const).continuousOn)
  let ρ := dist b x
  have hρ : 0 < ρ := by
    apply dist_pos.mpr
    intro heq
    exact hb.2 (heq.symm ▸ hxW)
  have hρr : ρ ≤ r := mem_closedBall.mp hb.1
  have hk (v) (hv : v ∈ ball x ρ) : v ∈ K :=
    mem_closedBall.mpr ((mem_ball.mp hv).le.trans hρr)
  have hw (v) (hv : v ∈ ball x ρ) : f v ∈ W := by
    by_contra h
    have hbb : v ∈ Bad := ⟨hk v hv,h⟩
    have hle : dist b x ≤ dist v x := hmin hbb
    exact (not_le_of_gt (mem_ball.mp hv)) hle
  have him (v) (hv : v ∈ ball x ρ) : f v ∈ d.param '' d.dom := by
    obtain ⟨t,ht,het⟩ := hw v hv
    exact ⟨t,hd (ball_subset_closedBall ht),het⟩
  have hdf (v) (hv : v ∈ ball x ρ) :
      DifferentiableAt ℝ (expression a.e c d) v :=
    (expressionDiff a c d (hc (hk v hv)) (him v hv)).restrictScalars ℝ
  have hbd (v) (hv : v ∈ ball x ρ) :
      ‖fderiv ℝ (expression a.e c d) v‖ ≤ M := hder v (hk v hv) (hw v hv)
  let C := d.param '' closedBall y (s/2)
  have hsmall (v) (hv : v ∈ ball x ρ) : f v ∈ C := by
    have hm := (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le
      hdf hbd (mem_ball_self hρ) hv
    have hm' : dist (expression a.e c d v) (expression a.e c d x) ≤ M * dist v x := by
      simpa only [dist_eq_norm] using hm
    have hxr : dist v x ≤ r := mem_closedBall.mp (hk v hv)
    have hle := mul_le_mul_of_nonneg_left hxr hM.le
    have htri := dist_triangle (expression a.e c d v) (expression a.e c d x) y
    refine ⟨expression a.e c d v,mem_closedBall.mpr ?_,(backData d (him v hv)).2.1⟩
    linarith
  have hC : IsClosed C := by
    have hcc : ContinuousOn d.param (closedBall y (s/2)) := by
      intro v hv
      have hle := mem_closedBall.mp hv
      exact (d.hol v (hd (mem_closedBall.mpr (by linarith)))).continuousAt.continuousWithinAt
    exact ((isCompact_closedBall y (s/2)).image_of_continuousOn hcc).isClosed
  have hsub : C ⊆ W := by
    rintro _ ⟨v,hv,rfl⟩
    have hle := mem_closedBall.mp hv
    exact ⟨v,mem_ball.mpr (by linarith),rfl⟩
  have hbc : f b ∉ C := fun h => hb.2 (hsub h)
  have hcl : b ∈ closure (ball x ρ) := by
    rw [closure_ball x hρ.ne']
    exact mem_closedBall.mpr le_rfl
  have hnb : f ⁻¹' Cᶜ ∈ 𝓝 b := hf b hb.1 (hC.isOpen_compl.mem_nhds hbc)
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp hcl _ hnb
  exact hv (hsmall v hv')

/-- Fixed metric version of the joint evaluation estimate. -/
private theorem jointEvaluation [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
    {ι : Type*} {l : Filter ι} {Ω : Forms n Y} (hΩ : Kahler Ω)
    (a : ι → Bihol n Y) (g : Y → Y)
    (he : ∀ i, pull (a i) Ω = Ω)
    (hg : ∀ x, Tendsto (fun i => (a i).e x) l (𝓝 (g x))) :
    ∀ x, Tendsto (fun p : ι × Y => (a p.1).e p.2) (l ×ˢ 𝓝 x) (𝓝 (g x)) := by
  intro x S hS
  obtain ⟨c,z,hz,hzx⟩ := cover (n := n) x
  obtain ⟨d,y,hy,hyg⟩ := cover (n := n) (g x)
  have hpos : ∀ w : Coord n, w ≠ 0 → 0 < Ω d y w (Complex.I • w) :=
    ((hΩ.1 d).2.2 y hy).2.2.1
  obtain ⟨M,hM,hbound⟩ := localBound (Ω d y) (Ω c z) hpos
  have ht : Tendsto (fun p : Coord n × Coord n => (Ω d p.2, Ω c p.1))
      (𝓝 z ×ˢ 𝓝 y) (𝓝 (Ω d y,Ω c z)) :=
    (((hΩ.1 d).1.continuousOn.continuousAt (d.openDom.mem_nhds hy)).tendsto.comp
      tendsto_snd).prodMk_nhds
      (((hΩ.1 c).1.continuousOn.continuousAt (c.openDom.mem_nhds hz)).tendsto.comp tendsto_fst)
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := Filter.mem_prod_iff.mp (ht.eventually hbound)
  have hys : d.param y ∈ S := hyg.symm ▸ mem_of_mem_nhds hS
  have hSy : S ∈ 𝓝 (d.param y) := by rw [hyg]; exact hS
  obtain ⟨s,hs,hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hQ (inter_mem (d.openDom.mem_nhds hy) ((d.hol y hy).continuousAt hSy)))
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hP (c.openDom.mem_nhds hz))
  let R := min r (s/8/M)
  have hR : 0 < R := lt_min hr (div_pos (by positivity) hM)
  have hsize : M*R < s/4 := by
    have hh : R*M ≤ s/8 := (le_div_iff₀ hM).mp (min_le_right _ _)
    rw [mul_comm M R]
    linarith only [hh,hs]
  have hR' : closedBall z R ⊆ closedBall z r :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hc : closedBall z R ⊆ c.dom := fun _ h => (hr' (hR' h)).2
  have hd : closedBall y s ⊆ d.dom := fun _ h => (hs' h).2.1
  have hsmall : ball y (s/4) ⊆ d.dom := by
    intro t ht'
    have hh := mem_ball.mp ht'
    exact hd (mem_closedBall.mpr (by linarith))
  have hop := openPatchImage d isOpen_ball hsmall
  have hstart : ∀ᶠ i in l, (a i).e (c.param z) ∈ d.param '' ball y (s/4) := by
    rw [hzx]
    exact hg x (hop.mem_nhds ⟨y,mem_ball_self (by positivity),hyg⟩)
  have hsource := openPatchImage c isOpen_ball
    (show ball z R ⊆ c.dom from fun _ h => hc (ball_subset_closedBall h))
  have hsz : x ∈ c.param '' ball z R := ⟨z,mem_ball_self hR,hzx⟩
  change {p : ι × Y | (a p.1).e p.2 ∈ S} ∈ l ×ˢ 𝓝 x
  refine mem_of_superset (rectangle hstart (hsource.mem_nhds hsz)) ?_
  rintro ⟨i,b⟩ ⟨hi',⟨q,hq,rfl⟩⟩
  have hder (t) (ht' : t ∈ closedBall z R)
      (hm : (a i).e (c.param t) ∈ d.param '' ball y s) :
      ‖fderiv ℝ (expression (a i).e c d) t‖ ≤ M := by
    obtain ⟨w,hw,hew⟩ := hm
    have hw' := ball_subset_closedBall hw
    have hwdom := hd hw'
    have hq' := hPQ (show (t,w) ∈ P ×ˢ Q from
      ⟨(hr' (hR' ht')).1,(hs' hw').1⟩)
    apply hq'
    intro e
    have hl := positiveLaw (a i) c d hΩ (hc ht')
      (show (a i).e (c.param t) ∈ d.param '' d.dom from ⟨w,hwdom,hew⟩) e
    have hex : expression (a i).e c d t = w := by
      unfold expression
      rw [← hew,back_left d hwdom]
    dsimp only at hl
    rw [hex,he i] at hl
    exact hl
  obtain ⟨w,hw,hew⟩ := stay (a i) c d z y hR hs hM hc hd hsize hi' hder
    q (ball_subset_closedBall hq)
  change (a i).e (c.param q) ∈ S
  rw [← hew]
  exact (hs' (ball_subset_closedBall hw)).2.2

/- Holomorphic limit argument in the topology of OrbitSmoothQuotient. -/
private theorem continuousLimit {ι Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] {l : Filter ι} [l.NeBot] (u : ι → Y → Y) (g : Y → Y)
    (h : ∀ x, Tendsto (fun p : ι × Y => u p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro x S hS
  obtain ⟨C,hC,hCc,hCS⟩ := exists_mem_nhds_isClosed_subset hS
  have hnear : {p : ι × Y | u p.1 p.2 ∈ C} ∈ l ×ˢ 𝓝 x := h x hC
  obtain ⟨I,hI,U,hU,hIU⟩ := Filter.mem_prod_iff.mp hnear
  change g ⁻¹' S ∈ 𝓝 x
  refine mem_of_superset hU ?_
  intro y hy
  apply hCS
  apply hCc.mem_of_tendsto (freeze (h y))
  filter_upwards [hI] with i hi
  exact hIU (show (i,y) ∈ I ×ˢ U from ⟨hi,hy⟩)

variable [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
private theorem analyticAtlas : IsManifold 𝓘(ℂ,Coord n) ⊤ Y := by
  apply isManifold_of_contDiffOn
  intro e f he hf
  have h := StructureGroupoid.compatible (contDiffGroupoid 1 𝓘(ℂ,Coord n)) he hf
  have hd := (mem_groupoid_of_pregroupoid.mp h).1
  let t := e.symm.trans f
  change ContDiffOn ℂ 1 t (t.source ∩ Set.range (id : Coord n → Coord n)) at hd
  change ContDiffOn ℂ ⊤ t (t.source ∩ Set.range (id : Coord n → Coord n))
  rw [Set.range_id, Set.inter_univ] at hd ⊢
  exact (NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd t.open_source
    (hd.differentiableOn (by simp))).contDiffOn t.open_source.uniqueDiffOn

private theorem holomorphicLimit {ι : Type} {l : Filter ι} [l.NeBot]
    (a : ι → Bihol n Y) (g : Y → Y)
    (h : ∀ x, Tendsto (fun p : ι × Y => (a p.1).e p.2)
      (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    MDifferentiable 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) g := by
  let : IsManifold 𝓘(ℂ,Coord n) ⊤ Y := analyticAtlas
  have hg := continuousLimit (fun i => (a i).e) g h
  intro x
  obtain ⟨c,hcx⟩ := cover (n := n) x
  obtain ⟨d,hdx⟩ := cover (n := n) (g x)
  let z := back c x
  have hz : z ∈ c.dom := (backData c hcx).1
  have hzx : c.param z = x := (backData c hcx).2.1
  have hgy : g (c.param z) ∈ d.param '' d.dom := by rw [hzx]; exact hdx
  let f (i : ι) := expression (a i).e c d
  let k := expression g c d
  have ht (y : Coord n) (hy : y ∈ c.dom) :
      Tendsto (fun p : ι × Coord n => (a p.1).e (c.param p.2))
        (l ×ˢ 𝓝 y) (𝓝 (g (c.param y))) :=
    (h (c.param y)).comp (tendsto_fst.prodMk
      ((c.hol _ hy).continuousAt.tendsto.comp tendsto_snd))
  have hnear : ∀ᶠ y in 𝓝 z, y ∈ c.dom ∧ g (c.param y) ∈ d.param '' d.dom := by
    have hc : ContinuousAt (g ∘ c.param) z :=
      hg.continuousAt.comp (c.hol _ hz).continuousAt
    have hin : ∀ᶠ y in 𝓝 z, y ∈ c.dom := c.openDom.mem_nhds hz
    have hout : ∀ᶠ y in 𝓝 z, g (c.param y) ∈ d.param '' d.dom :=
      hc (d.openImage.mem_nhds hgy)
    exact hin.and hout
  have hl : ∀ᶠ y in 𝓝 z, Tendsto (fun p : ι × Coord n => f p.1 p.2)
      (l ×ˢ 𝓝 y) (𝓝 (k y)) := by
    filter_upwards [hnear] with y hy
    exact (backData d hy.2).2.2.continuousAt.tendsto.comp (ht y hy.1)
  have hd : ∀ᶠ p in l ×ˢ 𝓝 z, DifferentiableAt ℂ (f p.1) p.2 := by
    filter_upwards [tendsto_snd.eventually (c.openDom.mem_nhds hz),
      (ht z hz).eventually (d.openImage.mem_nhds hgy)] with p hp hp'
    exact expressionDiff (a p.1) c d hp hp'
  have hk : MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) k z :=
    mdifferentiableAt_iff_differentiableAt.mpr (jointLimit l f k z hl hd).1
  have hdk : k z ∈ d.dom := (backData d hgy).1
  have hm := ((d.hol _ hdk).comp z hk).comp x (backData c hcx).2.2
  apply hm.congr_of_eventuallyEq
  filter_upwards [c.openImage.mem_nhds hcx,
    hg.continuousAt (d.openImage.mem_nhds hdx)] with y hy hy'
  change g y = d.param (back d (g (c.param (back c y))))
  rw [(backData c hy).2.1,(backData d hy').2.1]


/- Coefficient continuity before imposing a period condition. This is the
order-zero instance of the argument in OrbitPatchCharts. -/
private theorem transportSmooth (n : ℕ) : ContDiff ℝ ∞ (@transport n) := by
  exact (((ContinuousLinearMap.compL ℝ (Coord n) (Coord n) ℝ).flip.contDiff).comp
    contDiff_snd).clm_comp (contDiff_fst.clm_comp contDiff_snd)

omit [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private theorem pullCoefficient {P : Type} [TopologicalSpace P] (a : P → Bihol n Y)
    (ha : Continuous (fun t : P × Y => (a t.1).e t.2))
    {u : Forms n Y} (hu : Kahler u) (c : Patch n Y) (p : P)
    (z : Coord n) (hz : z ∈ c.dom) :
    ContinuousAt (fun b => pull (a b) u c z) p := by
  have hjet : SpatialJets 0 (fun b => pull (a b) u c) (p,z) := by
    let d := moved (a p) c
    let v : P × Coord n → Y := fun t => (a t.1).e (c.param t.2)
    let l (b : P) := expression (a b).e c d
    have hv (t : P × Coord n) (ht : t.2 ∈ c.dom) : ContinuousAt v t :=
      (ha.tendsto (t.1,c.param t.2)).comp ((continuous_fst.tendsto t).prodMk_nhds
        ((c.hol _ ht).continuousAt.tendsto.comp (continuous_snd.tendsto t)))
    have hbase : v (p,z) ∈ d.param '' d.dom := ⟨z,hz,rfl⟩
    have hnear : ∀ᶠ t in 𝓝 (p,z), t.2 ∈ c.dom ∧ v t ∈ d.param '' d.dom := by
      have hin : ∀ᶠ t in 𝓝 (p,z), t.2 ∈ c.dom :=
        (continuous_snd.tendsto (p,z)) (c.openDom.mem_nhds hz)
      have hout : ∀ᶠ t in 𝓝 (p,z), v t ∈ d.param '' d.dom :=
        hv (p,z) hz (d.openImage.mem_nhds hbase)
      exact hin.and hout
    have hl : SpatialJets (0+1) l (p,z) := by
      apply holomorphicJets
      filter_upwards [hnear] with t ht
      exact ⟨(backData d ht.2).2.2.continuousAt.comp (hv t ht.1),
        expressionDiff (a t.1) c d ht.1 ht.2⟩
    have hdom : l p z ∈ d.dom := (backData d hbase).1
    have hcoeff : SpatialJets 0 (fun _ : P => u d) (p,l p z) := by
      apply SpatialJets.fixed
      filter_upwards [d.openDom.mem_nhds hdom] with t ht
      exact (hu.1 d).1.contDiffAt (d.openDom.mem_nhds ht)
    have hpair := (hl.lower.comp hcoeff).pair hl.diff
    have ht := hpair.post (transport (n := n))
      (Eventually.of_forall fun _ => (transportSmooth n).contDiffAt)
    refine ht.congr ?_
    filter_upwards [hnear] with t h
    exact (coefficientLaw (a t.1) c d hu h.1 h.2).symm
  exact (show ContinuousAt (fun y : P × Coord n => pull (a y.1) u c y.2) (p,z)
    from hjet).comp (f := fun q : P => (q,z))
      (continuous_id.prodMk continuous_const).continuousAt

end FixedMetric

open FixedMetric

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E}
    {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

omit [IsTopologicalGroup G] [IsScalarTower ℝ ℂ E] in
/-- Every compact-open limit in the biholomorphism group of elements in
the identity component lies in that component, even for disconnected G. -/
private theorem limit_in_component (A : HolAction P n Y) (d : Bihol n Y)
    (h : underlyingMap d ∈ closure (range (fun v => underlyingMap (A.back v)))) :
    AutZero d := by
  choose U hcon hsub h1 hmem using A.aut
  let S := ⋃ g, U g
  have hs : IsPreconnected S := isPreconnected_iUnion
    ⟨_,mem_iInter.mpr h1⟩ hcon
  have hm : underlyingMap d ∈ closure S :=
    closure_mono (show range (fun v => underlyingMap (A.back v)) ⊆ S by
      rintro _ ⟨g,rfl⟩
      exact mem_iUnion.mpr ⟨g,hmem g⟩) h
  refine ⟨insert (underlyingMap d) S,
    hs.subset_closure (Set.subset_insert _ _) (Set.insert_subset hm subset_closure),
    ?_,Set.mem_insert_of_mem _ (mem_iUnion.mpr ⟨1,h1 1⟩),Set.mem_insert _ _⟩
  rintro f (rfl|hf)
  · exact ⟨d,rfl⟩
  · obtain ⟨g,hg⟩ := mem_iUnion.mp hf
    exact hsub g hg

/-- The stabilizer of any Kähler form in a closed holomorphic subgroup
of Aut₀(Y) is compact. Convergence is in the given topology on G. -/
theorem HolAction.stabilizer_isCompact (A : HolAction P n Y) {Ω : Forms n Y}
    (hΩ : Kahler Ω) : IsCompact (A.stabilizer Ω : Set G) := by
  let : IsManifold 𝓘(ℂ,Coord n) ⊤ Y := analyticAtlas
  let F := A.stabilizer Ω
  apply isCompact_iff_compactSpace.mpr
  apply isCompact_univ_iff.mp
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro t _
  let l : Filter ↥F := t
  have : l.NeBot := Ultrafilter.neBot _
  let f : ↥F → Bihol n Y := fun i => A.back i.val
  let k : ↥F → Bihol n Y := fun i => reverseBihol (f i)
  let b (x : Y) := (t.map (fun i => (f i).e x)).lim
  let c (x : Y) := (t.map (fun i => (k i).e x)).lim
  have hb (x : Y) : Tendsto (fun i => (f i).e x) l (𝓝 (b x)) :=
    Ultrafilter.le_nhds_lim _
  have hc (x : Y) : Tendsto (fun i => (k i).e x) l (𝓝 (c x)) :=
    Ultrafilter.le_nhds_lim _
  have hback (i : ↥F) : pull (f i) Ω = Ω := i.property
  have hinv (i : ↥F) : pull (k i) Ω = Ω := by
    calc
      _ = pull (k i) (pull (f i) Ω) := congrArg (pull (k i)) (hback i).symm
      _ = Ω := pull_reverse (k i) Ω
  have hB := jointEvaluation hΩ f b hback hb
  have hC := jointEvaluation hΩ k c hinv hc
  have left (x : Y) : c (b x) = x := by
    have ht := (hC (b x)).comp (tendsto_id.prodMk (hb x))
    have hu : Tendsto (fun i : ↥F => (k i).e ((f i).e x)) l (𝓝 x) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun i => ((f i).e.symm_apply_apply x).symm
    exact tendsto_nhds_unique ht hu
  have right (x : Y) : b (c x) = x := by
    have ht := (hB (c x)).comp (tendsto_id.prodMk (hc x))
    have hu : Tendsto (fun i : ↥F => (f i).e ((k i).e x)) l (𝓝 x) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun i => ((f i).e.apply_symm_apply x).symm
    exact tendsto_nhds_unique ht hu
  let e : Y ≃ₜ Y :=
    { toEquiv := ⟨b,c,left,right⟩
      continuous_toFun := continuousLimit (fun i => (f i).e) b hB
      continuous_invFun := continuousLimit (fun i => (k i).e) c hC }
  let d : Bihol n Y := ⟨e,holomorphicLimit f b hB,holomorphicLimit k c hC⟩
  let g : ↥F → G := Subtype.val
  let acting : G → C(Y,Y) := fun v => underlyingMap (A.back v)
  have hd : Tendsto (acting ∘ g) l (𝓝 (underlyingMap d)) := by
    apply ContinuousMap.tendsto_nhds_compactOpen.mpr
    intro K hK U hU hKU
    exact tube hK (fun i y => (f i).e y ∈ U)
      (fun y hy => hB y (hU.mem_nhds (hKU hy)))
  have hm : underlyingMap d ∈ closure (Set.range acting) :=
    mem_closure_of_tendsto hd (Eventually.of_forall fun i => ⟨g i,rfl⟩)
  have hz : AutZero d := limit_in_component A d hm
  obtain ⟨u,hu⟩ := A.closed d hz hm
  have hg : Tendsto g l (𝓝 u) := by
    have he : acting u = underlyingMap d :=
      ContinuousMap.ext (fun y => congrArg (fun q : Y ≃ₜ Y => q y) hu)
    apply A.embedding.tendsto_nhds_iff.mpr
    change Tendsto (acting ∘ g) l (𝓝 (acting u))
    rw [he]
    exact hd
  have huF : u ∈ F := by
    change pull (A.back u) Ω = Ω
    funext a z
    by_cases hz : z ∈ a.dom
    · have hh := (pullCoefficient A.back A.joint hΩ a u z hz).tendsto.comp hg
      have hh' : Tendsto (fun i => pull (A.back (g i)) Ω a z) l (𝓝 (Ω a z)) := by
        apply tendsto_const_nhds.congr'
        exact Eventually.of_forall fun i => (congrFun (congrFun (hback i) a) z).symm
      exact tendsto_nhds_unique hh hh'
    · exact ((hΩ.1 (moved (A.back u) a)).2.1 z hz).trans ((hΩ.1 a).2.1 z hz).symm
  refine ⟨⟨u,huF⟩,Set.mem_univ _,?_⟩
  exact (Topology.IsInducing.tendsto_nhds_iff
    (show Topology.IsInducing (Subtype.val : ↥F → G) from ⟨rfl⟩)).mpr hg

end ComplexFiberBundle.Geometry.Mabuchi.Orbit
end
