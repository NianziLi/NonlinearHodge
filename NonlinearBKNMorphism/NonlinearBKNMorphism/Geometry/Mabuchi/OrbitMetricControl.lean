import NonlinearBKNMorphism.Geometry.Mabuchi.OrbitPatchCharts

noncomputable section

open Filter Metric
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
  (Coord Bilinear Patch Forms Bihol MabuchiSpace pull)

namespace ComplexFiberBundle.Geometry.Mabuchi.OrbitControl

open OrbitLimits OrbitCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Properness argument for Lemma 5.26. Positivity in two fixed patches
bounds the differential of an isometry between nearby metrics. A first
exit argument keeps a whole source ball inside the target patch. -/

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y]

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
    ContinuousLinearMap.smul_apply,map_smul (p.1 (D v)) t (Complex.I • D v),
    smul_eq_mul,smul_eq_mul,hD v,pow_two,mul_assoc] at he
  exact lt_irrefl _ he

private theorem stay [T2Space Y] (a : Bihol n Y) (c d : Patch n Y)
    (x y : Coord n) {r s M : ℝ} (hr : 0 < r) (hs : 0 < s) (hM : 0 < M)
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

/-- A pointwise limit of holomorphic metric transporters is a joint
limit when the source and target forms converge smoothly. -/
theorem jointEvaluation [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
    {ι : Type*} {l : Filter ι} {w0 : Forms n Y}
    (a : ι → Bihol n Y) (g : Y → Y)
    (U V : ι → MabuchiSpace w0) (u v : MabuchiSpace w0)
    (he : ∀ i, (V i).val = pull (a i) (U i).val)
    (hg : ∀ x, Tendsto (fun i => (a i).e x) l (𝓝 (g x))) :
    letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
    Tendsto U l (𝓝 u) → Tendsto V l (𝓝 v) → ∀ x,
      Tendsto (fun p : ι × Y => (a p.1).e p.2) (l ×ˢ 𝓝 x) (𝓝 (g x)) := by
  letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
  intro hU hV x S hS
  obtain ⟨c,z,hz,hzx⟩ := cover (n := n) x
  obtain ⟨d,y,hy,hyg⟩ := cover (n := n) (g x)
  have hpos : ∀ w : Coord n, w ≠ 0 → 0 < u.val d y w (Complex.I • w) :=
    ((u.property.2.1.1 d).2.2 y hy).2.2.1
  obtain ⟨M,hM,hbound⟩ := localBound (u.val d y) (v.val c z) hpos
  let L := l ×ˢ (𝓝 z ×ˢ 𝓝 y)
  have ht : Tendsto (fun p : ι × Coord n × Coord n =>
      ((U p.1).val d p.2.2,(V p.1).val c p.2.1)) L
      (𝓝 (u.val d y,v.val c z)) :=
    ((valueLimit U u hU d y hy).comp (tendsto_fst.prodMk
      (tendsto_snd.comp tendsto_snd))).prodMk_nhds
      ((valueLimit V v hV c z hz).comp (tendsto_fst.prodMk
        (tendsto_fst.comp tendsto_snd)))
  obtain ⟨I,hI,T,hT,hIT⟩ := Filter.mem_prod_iff.mp (ht.eventually hbound)
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := Filter.mem_prod_iff.mp hT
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
  refine mem_of_superset (rectangle (inter_mem hI hstart) (hsource.mem_nhds hsz)) ?_
  rintro ⟨i,b⟩ ⟨⟨hi,hi'⟩,⟨q,hq,rfl⟩⟩
  have hder (t) (ht' : t ∈ closedBall z R)
      (hm : (a i).e (c.param t) ∈ d.param '' ball y s) :
      ‖fderiv ℝ (expression (a i).e c d) t‖ ≤ M := by
    obtain ⟨w,hw,hew⟩ := hm
    have hw' := ball_subset_closedBall hw
    have hwdom := hd hw'
    have hq' := hPQ (show (t,w) ∈ P ×ˢ Q from
      ⟨(hr' (hR' ht')).1,(hs' hw').1⟩)
    have hb := hIT (show (i,t,w) ∈ I ×ˢ T from ⟨hi,hq'⟩)
    apply hb
    intro e
    have hl := positiveLaw (a i) c d (U i).property.2.1 (hc ht')
      (show (a i).e (c.param t) ∈ d.param '' d.dom from ⟨w,hwdom,hew⟩) e
    have hex : expression (a i).e c d t = w := by
      unfold expression
      rw [← hew,back_left d hwdom]
    dsimp only at hl
    rw [hex,← he i] at hl
    exact hl
  obtain ⟨w,hw,hew⟩ := stay (a i) c d z y hR hs hM hc hd hsize hi' hder
    q (ball_subset_closedBall hq)
  change (a i).e (c.param q) ∈ S
  rw [← hew]
  exact (hs' (ball_subset_closedBall hw)).2.2

end ComplexFiberBundle.Geometry.Mabuchi.OrbitControl

end