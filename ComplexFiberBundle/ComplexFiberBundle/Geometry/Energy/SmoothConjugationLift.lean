import ComplexFiberBundle.Geometry.Energy.ConjugationCoordinates

/-!
Li–Sheng, Joint moduli spaces of stable Higgs bundles, Lemma 6.28.
Second countability handles immersed conjugation orbits without an
embedded-orbit assumption. A finite family of differential kernels
suffices, so the index set can be the entire set of based loops.
-/

noncomputable section
open Filter Set Metric TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Energy.GaugeVariation

set_option maxHeartbeats 2700000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
  {ι : Type*}

private theorem densePoint {X : Type*} [TopologicalSpace X] {S : Set X}
    (hd : Dense S) {x : X} {P : X → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ y ∈ S, P y := by
  haveI : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
  have h₁ : ∀ᶠ y in 𝓝[S] x, y ∈ S := self_mem_nhdsWithin
  have h₂ : ∀ᶠ y in 𝓝[S] x, P y := mem_nhdsWithin_of_mem_nhds h
  exact (h₁.and h₂).exists

private theorem avoidSequence (r : ℕ → ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ y ∈ Ioo (0 : ℝ) a, ∀ n, y ≠ r n := by
  have ho (n : ℕ) : IsOpen (({r n} : Set ℝ)ᶜ) := isClosed_singleton.isOpen_compl
  have hd (n : ℕ) : Dense (({r n} : Set ℝ)ᶜ) := by
    intro t
    by_cases ht : t = r n
    · subst t
      exact mem_closure_iff_nhdsWithin_neBot.mpr inferInstance
    · exact subset_closure ht
  have h : Dense (⋂ n : ℕ, ({r n} : Set ℝ)ᶜ) := by
    apply dense_iInter_of_isOpen <;> assumption
  obtain ⟨t,ht₁,ht₂⟩ := exists_between ha
  obtain ⟨y,hy,hya⟩ := densePoint h
    (show ∀ᶠ y in 𝓝 t, y ∈ Ioo 0 a from isOpen_Ioo.mem_nhds ⟨ht₁,ht₂⟩)
  exact ⟨y,hya,fun n => mem_iInter.mp hy n⟩

include E in
private theorem countableCurve (f : ℝ → G) {S : Set ℝ}
    (ho : IsOpen S) (hc : IsPreconnected S)
    (hf : ∀ x ∈ S, ContinuousAt f x) (r : ℕ → G)
    (hr : ∀ x ∈ S, ∃ n, f x = r n) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    f b = f a := by
  let c := unitChart E G
  let u := c (1 : G)
  have h₁ : (1 : G) ∈ c.source := mem_chart_source E _
  refine constantOnConnected hc f ?_ ha hb
  intro x hx
  let v (t : ℝ) := f t * (f x)⁻¹
  let z (t : ℝ) := ‖c (v t) - u‖
  have hv : v x = 1 := mul_inv_cancel _
  have hvm : v x ∈ c.source := by rw [hv]; exact h₁
  have hct : ContinuousAt v x := (hf x hx).mul continuousAt_const
  have hn : ∀ᶠ t in 𝓝 x, t ∈ S ∧ v t ∈ c.source :=
    (show ∀ᶠ t in 𝓝 x, t ∈ S from ho.mem_nhds hx).and
      (hct.preimage_mem_nhds (c.open_source.mem_nhds hvm))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hn
  have hx' : x ∈ ball x δ := Metric.mem_ball_self hδ
  have hz : ContinuousOn z (ball x δ) := by
    intro y hy
    have hcy : ContinuousAt v y := (hf y (hball hy).1).mul continuousAt_const
    exact (((c.continuousAt (hball hy).2).comp hcy).sub
      continuousAt_const).norm.continuousWithinAt
  have hz₀ : z x = 0 := by simp only [z,hv,u,sub_self,norm_zero]
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  have he : z y = 0 := by
    by_contra hne
    have hpos : 0 < z y := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨w,hw,havoid⟩ := avoidSequence
      (fun n => ‖c (r n * (f x)⁻¹) - u‖) hpos
    have hw' : w ∈ Icc (z x) (z y) := by rw [hz₀]; exact ⟨hw.1.le,hw.2.le⟩
    obtain ⟨t,ht,htw⟩ := (convex_ball x δ).isPreconnected.intermediate_value hx' hy hz hw'
    obtain ⟨n,heq⟩ := hr t (hball ht).1
    apply havoid n
    rw [← heq]
    exact htw.symm
  have he' : c (v y) = c 1 := sub_eq_zero.mp (norm_eq_zero.mp he)
  have he'' := congrArg (fun q : E => c.symm q) he'
  rw [c.left_inv (hball hy).2,c.left_inv h₁] at he''
  change f y * (f x)⁻¹ = 1 at he''
  calc
    f y = f y * (f x)⁻¹ * f x := by group
    _ = f x := by rw [he'',one_mul]

private theorem finiteKernels (K : ι → Submodule ℝ E) :
    ∃ s : Finset ι, ∀ v : E, (∀ i ∈ s, v ∈ K i) → ∀ i, v ∈ K i := by
  classical
  let R (s : Finset ι) : Submodule ℝ E := ⨅ i ∈ s, K i
  have mem (s : Finset ι) (v : E) : v ∈ R s ↔ ∀ i ∈ s, v ∈ K i := by
    simp only [R,Submodule.mem_iInf]
  have ex : ∃ d : ℕ, ∃ s : Finset ι, Module.finrank ℝ (R s) = d := ⟨_,∅,rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec ex
  refine ⟨s,?_⟩
  intro v hv i
  have hle : R (insert i s) ≤ R s := by
    intro w hw
    exact (mem s w).mpr fun j hj => (mem (insert i s) w).mp hw j
      (Finset.mem_insert.mpr (Or.inr hj))
  have hd : Module.finrank ℝ (R s) ≤ Module.finrank ℝ (R (insert i s)) := by
    rw [hs]
    exact Nat.find_min' ex ⟨insert i s,rfl⟩
  have he := Submodule.eq_of_le_of_finrank_le hle hd
  have hvi : v ∈ R (insert i s) := by rw [he]; exact (mem s v).mpr hv
  exact (mem (insert i s) v).mp hvi i (Finset.mem_insert_self i s)

private theorem prepareTuple [Fintype ι] (H : ℝ → ι → G)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i,
      ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun s => H s i) t) :
    ∃ (N : (ι → E) → G) (b : ℝ → G), b 0 = 1 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ b t ∧
        ∀ g : G, (∀ i, H t i = conjBy g (H 0 i)) →
        ∀ k : G, Detects (unitChart E G) (H 0) k →
        ∀ᶠ l in 𝓝 g, conjBy (N (tuple (unitChart E G) (H 0) l) * l) k =
          conjBy (b t * g) k := by
  let c := unitChart E G
  let u := c (1 : G)
  let a : ι → E := fun _ => u
  let q := tupleAction c (H 0)
  let Z := ((0 : ℝ),u)
  have hc : (1 : G) ∈ c.source := mem_chart_source E _
  have hu : c.symm u = 1 := c.left_inv hc
  have hq₀ : q (u,a) = a := by
    funext i
    change c (conjBy (c.symm u) (c.symm u * H 0 i) * (H 0 i)⁻¹) = c 1
    rw [hu,one_mul,conjBy_one,mul_inv_cancel]
  have hq := actionRegular (E := E) (H 0)
  obtain ⟨π,n,hna,hn,hrank⟩ := normalizeOrbit q u a (hq.mono fun _ h => h.1)
  have hD : fderiv ℝ (fun x => q (x,a)) u = baseD c (H 0) := actionAtBase (H 0)
  rw [hD] at hrank
  let raw (p : ℝ × E) (i : ι) := conjBy (c.symm p.2) (H p.1 i) * (H 0 i)⁻¹
  let Y (p : ℝ × E) (i : ι) := c (raw p i)
  have hraw₀ (i : ι) : raw Z i = 1 := by
    change conjBy (c.symm u) (H 0 i) * (H 0 i)⁻¹ = 1
    rw [hu,conjBy_one,mul_inv_cancel]
  have hY₀ : Y Z = a := funext fun i => congrArg c (hraw₀ i)
  have hfst : ContinuousAt (fun p : ℝ × E => p.1) Z := continuousAt_fst
  have hsnd : ContinuousAt (fun p : ℝ × E => p.2) Z := continuousAt_snd
  have hsrc : ∀ᶠ p in 𝓝 Z, p.2 ∈ c.target :=
    hsnd.preimage_mem_nhds (c.open_target.mem_nhds (c.map_source hc))
  have hraw : ∀ᶠ p in 𝓝 Z, ∀ i, ContMDiffAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) ∞
      (fun x => raw x i) p := by
    filter_upwards [hsrc,hfst.eventually hs] with p hp ht
    intro i
    have hl : ContMDiffAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) ∞ (fun x => c.symm x.2) p :=
      (inverseChartSmooth hp).comp p (contMDiffAt_iff_contDiffAt.mpr
        (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffAt)
    have hh : ContMDiffAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) ∞ (fun x => H x.1 i) p :=
      (ht i).comp p (contMDiffAt_iff_contDiffAt.mpr
        (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contDiffAt)
    exact (smoothConj hl hh).mul contMDiffAt_const
  have hY : ∀ᶠ p in 𝓝 Z, ContDiffAt ℝ ∞ Y p ∧ ∀ i, raw p i ∈ c.source :=
    chartTupleNear raw Z hraw₀ hraw
  have hYt : Tendsto Y (𝓝 Z) (𝓝 a) := by
    rw [← hY₀]
    exact hY.self_of_nhds.1.continuousAt
  let B (p : ℝ × E) := (n (Y p),Y p)
  let N (y : ι → E) := c.symm (n y)
  let F (p : ℝ × E) := N (Y p) * c.symm p.2
  have hB₀ : B Z = (u,a) := by simp only [B,hY₀,hna]
  have hF₀ : F Z = 1 := by
    change c.symm (n (Y Z)) * c.symm u = 1
    rw [hY₀,hna,hu,one_mul]
  have hnc : ContinuousAt n (Y Z) := by rw [hY₀]; exact hn.self_of_nhds.1.continuousAt
  have hBc : ContinuousAt B Z :=
    (hnc.comp hY.self_of_nhds.1.continuousAt).prodMk hY.self_of_nhds.1.continuousAt
  have hBt : Tendsto B (𝓝 Z) (𝓝 (u,a)) := by rw [← hB₀]; exact hBc
  have hqt : Tendsto q (𝓝 (u,a)) (𝓝 a) := by
    have h : Tendsto q (𝓝 (u,a)) (𝓝 (q (u,a))) := hq.self_of_nhds.1.continuousAt
    rw [hq₀] at h
    exact h
  have hnt : Tendsto n (𝓝 a) (𝓝 u) := by
    have h : Tendsto n (𝓝 a) (𝓝 (n a)) := hn.self_of_nhds.1.continuousAt
    rw [hna] at h
    exact h
  have hnsource : ∀ᶠ p in 𝓝 Z, n (Y p) ∈ c.target :=
    (hnt.comp hYt).eventually (c.open_target.mem_nhds (c.map_source hc))
  have hall : ∀ᶠ p in 𝓝 Z,
      ContMDiffAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) ∞ F p ∧
      (∀ i, raw p i ∈ c.source) ∧ (∀ i, moved c (H 0) (B p) i ∈ c.source) ∧
      SpansAt (baseD c (H 0)) π (fun x => q (x,q (B p))) u ∧
      π (q (B p)) = π a := by
    filter_upwards [hY,hsrc,hYt.eventually hn,hnsource,hBt.eventually hq,
      (hqt.comp hBt).eventually hrank] with p hpy hps hpn hpn' hpq hpr
    have h₁ : ContMDiffAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) ∞ (fun x => N (Y x)) p :=
      (inverseChartSmooth hpn').comp p
        (contMDiffAt_iff_contDiffAt.mpr (hpn.1.comp p hpy.1))
    have h₂ : ContMDiffAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) ∞ (fun x => c.symm x.2) p :=
      (inverseChartSmooth hps).comp p (contMDiffAt_iff_contDiffAt.mpr
        (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffAt)
    exact ⟨h₁.mul h₂,hpy.2,hpq.2,hpr,hpn.2.trans (congrArg π hq₀)⟩
  refine ⟨N,fun t => F (t,u),hF₀,?_⟩
  filter_upwards [rectangleEventually hall] with t ht
  have hline : ContDiffAt ℝ ∞ (fun s : ℝ => (s,u)) t :=
    contDiffAt_id.prodMk contDiffAt_const
  refine ⟨ht.self_of_nhds.1.comp t (contMDiffAt_iff_contDiffAt.mpr hline),?_⟩
  intro g hg k hk
  let w (x : E) := F (t,x) * g
  have eraw (x : E) (i : ι) : raw (t,x) i =
      conjBy (c.symm x * g) (H 0 i) * (H 0 i)⁻¹ := by
    change conjBy (c.symm x) (H t i) * (H 0 i)⁻¹ = _
    rw [hg,conjBy_mul]
  have ew (x : E) : w x = N (tuple c (H 0) (c.symm x * g)) * (c.symm x * g) := by
    have ey : Y (t,x) = tuple c (H 0) (c.symm x * g) :=
      funext fun i => congrArg c (eraw x i)
    change N (Y (t,x)) * c.symm x * g = _
    rw [ey,mul_assoc]
  have hw : ∀ᶠ x in 𝓝 u,
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ w x ∧ InChart c (H 0) (w x) ∧
      SpansAt (baseD c (H 0)) π (fun z => q (z,tuple c (H 0) (w x))) u ∧
      π (tuple c (H 0) (w x)) = π a := by
    filter_upwards [ht] with x hx
    have hp : ContDiffAt ℝ ∞ (fun z : E => (t,z)) x :=
      contDiffAt_const.prodMk contDiffAt_id
    have hws : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ w x :=
      (hx.1.comp x (contMDiffAt_iff_contDiffAt.mpr hp)).mul contMDiffAt_const
    have he (i : ι) : moved c (H 0) (B (t,x)) i = conjBy (w x) (H 0 i) * (H 0 i)⁻¹ := by
      change conjBy (N (Y (t,x))) (c.symm (c (raw (t,x) i)) * H 0 i) * (H 0 i)⁻¹ =
        conjBy (N (Y (t,x)) * c.symm x * g) (H 0 i) * (H 0 i)⁻¹
      rw [c.left_inv (hx.2.1 i),eraw]
      unfold conjBy
      group
    have hte : q (B (t,x)) = tuple c (H 0) (w x) := funext fun i => congrArg c (he i)
    refine ⟨hws,?_,?_,?_⟩
    · intro i
      rw [← he]
      exact hx.2.2.1 i
    · rw [← hte]
      exact hx.2.2.2.1
    · rw [← hte]
      exact hx.2.2.2.2
  have hconst := sliceConstant (H 0) k π (π a) w hk hw
  have hct : ContinuousAt (fun l : G => l * g⁻¹) g := continuousAt_id.mul continuousAt_const
  have hgm : g * g⁻¹ ∈ c.source := by rw [mul_inv_cancel]; exact hc
  have htend : Tendsto (fun l : G => c (l * g⁻¹)) (𝓝 g) (𝓝 u) := by
    have h : Tendsto (fun l : G => c (l * g⁻¹)) (𝓝 g) (𝓝 (c (g * g⁻¹))) :=
      (c.continuousAt hgm).tendsto.comp hct.tendsto
    rw [mul_inv_cancel] at h
    exact h
  filter_upwards [htend.eventually hconst,
    hct.preimage_mem_nhds (c.open_source.mem_nhds hgm)] with l hl hm
  have el : l * g⁻¹ * g = l := by group
  rw [ew (c (l * g⁻¹)),c.left_inv hm,el] at hl
  exact hl

/-- A simultaneous conjugacy orbit of an arbitrary collection of group
elements has the smooth curve lifting property at its base point. -/
theorem smoothConjugators [SecondCountableTopology G] (H : ℝ → ι → G)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i,
      ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun s => H s i) t)
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ g : G, ∀ i, H t i = conjBy g (H 0 i)) :
    ∃ b : ℝ → G, b 0 = 1 ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ b t ∧ ∀ i, conjBy (b t) (H t i) = H 0 i := by
  classical
  let c := unitChart E G
  let K (i : ι) := (fderiv ℝ (entry c (H 0 i)) (c 1)).toLinearMap.ker
  obtain ⟨s,hs₀⟩ := finiteKernels K
  let h (t : ℝ) (i : ↥s) := H t i.val
  have hd (k : ι) : Detects c (h 0) (H 0 k) := by
    intro v hv
    refine hs₀ v ?_ k
    intro i hi
    change fderiv ℝ (entry c (h 0 ⟨i,hi⟩)) (c 1) v = 0
    exact (baseApply (E := E) (h 0) ⟨i,hi⟩ v).symm.trans
      (congrFun hv ⟨i,hi⟩)
  obtain ⟨N,b,hb₀,hb⟩ := prepareTuple (E := E) h
    (hs.mono fun _ ht i => ht i.val)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hb.and (hs.and hf))
  obtain ⟨d,hdense⟩ := exists_dense_seq G
  refine ⟨b,hb₀,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  refine ⟨(hball ht).1.1,?_⟩
  intro k
  let f (y : ℝ) := conjBy (b y) (H y k)
  let R (n : ℕ) := conjBy (N (tuple c (h 0) (d n)) * d n) (H 0 k)
  have hcont : ∀ y ∈ ball (0 : ℝ) r, ContinuousAt f y := by
    intro y hy
    exact (smoothConj (hball hy).1.1 ((hball hy).2.1 k)).continuousAt
  have hcount : ∀ y ∈ ball (0 : ℝ) r, ∃ n, f y = R n := by
    intro y hy
    obtain ⟨g,hg⟩ := (hball hy).2.2
    have hl := (hball hy).1.2 g (fun i => hg i.val) (H 0 k) (hd k)
    obtain ⟨l,⟨n,hn⟩,he⟩ := densePoint (S := range d) hdense hl
    refine ⟨n,?_⟩
    change conjBy (b y) (H y k) = conjBy (N (tuple c (h 0) (d n)) * d n) (H 0 k)
    rw [hg k,← conjBy_mul,hn]
    exact he.symm
  have he := countableCurve (E := E) f Metric.isOpen_ball
    (convex_ball (0 : ℝ) r).isPreconnected hcont R hcount (Metric.mem_ball_self hr) ht
  change conjBy (b t) (H t k) = conjBy (b 0) (H 0 k) at he
  rw [hb₀,conjBy_one] at he
  exact he

end ComplexFiberBundle.Geometry.Energy.GaugeVariation
end
