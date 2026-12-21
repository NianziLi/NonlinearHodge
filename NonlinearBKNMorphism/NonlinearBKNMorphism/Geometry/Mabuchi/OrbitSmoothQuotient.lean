import NonlinearBKNMorphism.Geometry.Mabuchi.PullbackVariation
import NonlinearBKNMorphism.Geometry.Mabuchi.OrbitMetricControl
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic
import NonlinearBKNMorphism.Geometry.Mabuchi.PullbackFiniteObservationCharts
import Mathlib.Geometry.Manifold.Algebra.LieGroup

noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Orbit
open LieChart FiniteObservationCharts
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace E G] {P : LieChart G E}
    {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- Smooth homogeneous quotient with a separating differential of the
orbit map in the preferred charts. The topology is the quotient topology. -/
structure SmoothOrbitQuotient (A : HolAction P n Y) (Ω : Forms n Y)
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace W (G ⧸ A.stabilizer Ω)] : Prop where
  proj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (project (A.stabilizer Ω))
  act : ContMDiff ((𝓘(ℝ,E)).prod 𝓘(ℝ,W)) 𝓘(ℝ,W) ∞
    (fun x : G × (G ⧸ A.stabilizer Ω) => x.1 • x.2)
  lift : ∀ q : G ⧸ A.stabilizer Ω, ∃ s : (G ⧸ A.stabilizer Ω) → G,
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ s q ∧
      ∀ᶠ x in 𝓝 q, project (A.stabilizer Ω) (s x) = x
  immersion : ∀ (q : G ⧸ A.stabilizer Ω) (v : W),
    (∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom → ∀ a b,
      fderiv ℝ (fun t : W => A.orbit Ω (rep ((chartAt W q).symm t)) c z a b)
        (chartAt W q q) v = 0) → v = 0

namespace QuotientCharts

private lemma finiteFactor {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : (ι → ℝ) →L[ℝ] W) (hL : UsesFinitelyMany L) :
    ∃ (J : Set ι) (_ : Fintype ↥J) (C : (↥J → ℝ) →L[ℝ] W),
      ∀ u, L u = C (fun i => u i.val) := by
  classical
  obtain ⟨J,hJ,he⟩ := hL
  let : Fintype ↥J := hJ.fintype
  let ext : (↥J → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun u i => if hi : i ∈ J then u ⟨i,hi⟩ else 0
      map_add' := by
        intro u v
        funext i
        by_cases hi : i ∈ J <;> simp [hi]
      map_smul' := by
        intro c u
        funext i
        by_cases hi : i ∈ J <;> simp [hi] }
  refine ⟨J,inferInstance,LinearMap.toContinuousLinearMap (L.toLinearMap.comp ext),?_⟩
  intro u
  change L u = L (ext (fun i => u i.val))
  apply he
  intro i hi
  simp [ext,hi]

omit [Group G] [IsTopologicalGroup G] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private lemma finiteSmooth {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : (ι → ℝ) →L[ℝ] W) (hL : UsesFinitelyMany L) {F : G → ι → ℝ}
    (h : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun g => F g i)) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (fun g => L (F g)) := by
  obtain ⟨J,_,C,hC⟩ := finiteFactor L hL
  let f : G → ↥J → ℝ := fun g i => F g i.val
  have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,↥J → ℝ) ∞ f :=
    contMDiff_pi_module_iff.mpr fun i => h i.val
  rw [show (fun g => L (F g)) = C ∘ f from funext (fun g => hC (F g))]
  exact C.contDiff.contMDiff.comp hf

private lemma finiteImmersion {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : (ι → ℝ) →L[ℝ] W) (hL : UsesFinitelyMany L) {F : W → ι → ℝ}
    (x v : W) (he : ∀ᶠ t in 𝓝 x, L (F t) = t)
    (hs : ∀ i, DifferentiableAt ℝ (fun t => F t i) x)
    (hz : ∀ i, fderiv ℝ (fun t => F t i) x v = 0) : v = 0 := by
  obtain ⟨J,_,C,hC⟩ := finiteFactor L hL
  let f : W → ↥J → ℝ := fun t i => F t i.val
  have hf : DifferentiableAt ℝ f x := differentiableAt_pi.mpr fun i => hs i.val
  have heq : C ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [he] with t ht
    exact (hC (F t)).symm.trans ht
  have hd := (C.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq heq.symm
  have hzero : fderiv ℝ f x v = 0 := by
    funext i
    have hi := ((ContinuousLinearMap.proj i : (↥J → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x
      hf.hasFDerivAt).unique (hs i.val).hasFDerivAt
    exact (congrArg (fun l : W →L[ℝ] ℝ => l v) hi).trans (hz i.val)
  have hv := congrArg (fun l : W →L[ℝ] W => l v) ((hasFDerivAt_id x).unique hd)
  change v = C (fderiv ℝ f x v) at hv
  rwa [hzero,map_zero] at hv

private abbrev Samples (n : ℕ) (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] :=
  Patch n Y × Coord n × Coord n × Coord n

variable (A : HolAction P n Y) {Ω : Forms n Y}

private def read (Ω : Forms n Y) (q : G ⧸ A.stabilizer Ω) (i : Samples n Y) : ℝ :=
  A.orbit Ω (rep q) i.1 i.2.1 i.2.2.1 i.2.2.2

omit [ChartedSpace E G] in
private lemma read_project (g : G) (i : Samples n Y) :
    read A Ω (project (A.stabilizer Ω) g) i =
      A.orbit Ω g i.1 i.2.1 i.2.2.1 i.2.2.2 := by
  unfold read
  rw [A.orbit_project (project_rep _)]

omit [ChartedSpace E G] in
private lemma read_smul (g : G) (q : G ⧸ A.stabilizer Ω) (i : Samples n Y) :
    read A Ω (g • q) i = read A Ω q (move (A.back g) i.1,i.2) := by
  have hg : g • q = project (A.stabilizer Ω) (g * rep q) :=
    congrArg (fun x => g • x) (project_rep q).symm
  rw [hg,read_project,A.orbit_mul]
  rfl

omit [ChartedSpace E G] in
private lemma read_injective (Ω : Forms n Y) : Function.Injective (read A Ω) := by
  intro q r he
  have h : A.orbit Ω (rep q) = A.orbit Ω (rep r) := by
    funext c z
    ext u v
    exact congrFun he (c,z,u,v)
  have heq : project (A.stabilizer Ω) (rep q) = project (A.stabilizer Ω) (rep r) := by
    apply (project_eq _ _ _).mpr
    change A.orbit Ω ((rep q)⁻¹ * rep r) = Ω
    rw [A.orbit_mul,← h,← A.orbit_mul,inv_mul_cancel,A.orbit_one]
  simpa only [project_rep] using heq

variable [LieGroup 𝓘(ℝ,E) ∞ G]
    (h : Kahler Ω) (he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (1 : G))

include h he in
private lemma read_smooth (i : Samples n Y) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞
      (fun g => read A Ω (project (A.stabilizer Ω) g) i) := by
  intro g
  let s : G → G := fun t => g⁻¹ * t
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ s g :=
    contMDiffAt_const.mul contMDiffAt_id
  have hs0 : s g = 1 := inv_mul_cancel _
  have he' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (P.e ∘ s) g := he.comp_of_eq hs hs0
  have e0 : (P.e ∘ s) g = 0 := by rw [Function.comp_apply,hs0,P.centre]
  have ho := A.coefficient_at h (move (A.back g) i.1) i.2.1 i.2.2.1 i.2.2.2
  apply (ho.contMDiffAt.comp_of_eq he' e0).congr_of_eventuallyEq
  filter_upwards [hs.continuousAt (P.e.open_source.mem_nhds (hs0.symm ▸ P.one_mem))]
    with t ht
  simp only [Function.comp_apply,P.e.left_inv ht,read_project]
  change _ = pull (A.back g) (A.orbit Ω (s t)) i.1 i.2.1 i.2.2.1 i.2.2.2
  rw [← A.orbit_mul,show g * s t = t from mul_inv_cancel_left _ _]

private def Regular (A : HolAction P n Y) (Ω : Forms n Y)
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (F : D → G ⧸ A.stabilizer Ω) (x : D) : Prop :=
  ∃ f : D → G, ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f x ∧ ∀ᶠ t in 𝓝 x,
    project (A.stabilizer Ω) (f t) = F t

omit [LieGroup 𝓘(ℝ,E) ∞ G] in
private lemma regular_comp {D B : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {F : D → G ⧸ A.stabilizer Ω}
    {l : B → D} {x : B} (hf : Regular A Ω F (l x)) (hl : ContDiffAt ℝ ∞ l x) :
    Regular A Ω (F ∘ l) x := by
  obtain ⟨f,hf,ef⟩ := hf
  exact ⟨f ∘ l,hf.comp x hl.contMDiffAt,hl.continuousAt.eventually ef⟩

include h he in
private lemma regular_read {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F : D → G ⧸ A.stabilizer Ω} {x : D}
    (hf : Regular A Ω F x) (i : Samples n Y) :
    ContDiffAt ℝ ∞ (fun t => read A Ω (F t) i) x := by
  obtain ⟨f,hf,ef⟩ := hf
  apply (((read_smooth A h he i (f x)).comp x hf).contDiffAt).congr_of_eventuallyEq
  filter_upwards [ef] with t ht
  simp only [Function.comp_apply,ht]

private structure Sheet (A : HolAction P n Y) (Ω : Forms n Y)
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  e : OpenPartialHomeomorph (G ⧸ A.stabilizer Ω) W
  L : (Samples n Y → ℝ) →L[ℝ] W
  finite : UsesFinitelyMany L
  byGroup : G
  coord : ∀ q, e q = L (read A Ω (byGroup • q))
  reg : ∀ t ∈ e.target, Regular A Ω e.symm t

include h he in
private theorem oneSheet [FiniteDimensional ℝ E]
    (hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e.symm P.e.target) :
    ∃ (W : Submodule ℝ E) (S : Sheet A Ω W), S.e.source.Nonempty := by
  let F := project (A.stabilizer Ω) ∘ P.e.symm
  have hreg : ∀ x ∈ P.e.target, Regular A Ω F x := by
    intro x hx
    exact ⟨P.e.symm,hi.contMDiffAt (P.e.open_target.mem_nhds hx),Eventually.of_forall fun _ => rfl⟩
  have hop : ∀ U ⊆ P.e.target, IsOpen U → IsOpen (F '' U) := by
    intro U hU hU'
    unfold F
    rw [Set.image_comp]
    exact QuotientGroup.isOpenMap_coe _ (openImage P.e.symm hU' hU)
  obtain ⟨W,V,σ,H,L,ho,hn,himage,hσ,hH,hL,hl⟩ := localGraph (read A Ω)
    (read_injective A Ω) (Regular A Ω (D := E)) (fun _ _ => regular_read A h he)
    (fun _ _ _ => regular_comp A) P.e.open_target ⟨0,P.zero_mem⟩ F hreg hop
  let f := H ∘ σ
  have hreg' : ∀ t ∈ V, Regular A Ω f t :=
    fun t ht => regular_comp A (hH t ht) hσ.contDiffAt
  have hc : Continuous (L ∘ read A Ω) := by
    apply (QuotientGroup.isQuotientMap_mk (A.stabilizer Ω)).continuous_iff.mpr
    exact (finiteSmooth L hL (read_smooth A h he)).continuous
  let e : OpenPartialHomeomorph (G ⧸ A.stabilizer Ω) W :=
    { toFun := L ∘ read A Ω
      invFun := f
      source := f '' V
      target := V
      map_source' := by
        rintro _ ⟨t,ht,rfl⟩
        change L (read A Ω (H (σ t))) ∈ V
        rwa [hl t ht]
      map_target' := fun t ht => ⟨t,ht,rfl⟩
      left_inv' := by
        rintro _ ⟨t,ht,rfl⟩
        exact congrArg f (hl t ht)
      right_inv' := hl
      open_source := himage
      open_target := ho
      continuousOn_toFun := hc.continuousOn
      continuousOn_invFun := by
        intro t ht
        obtain ⟨s,hs,es⟩ := hreg' t ht
        have hmf : ContinuousAt (project (A.stabilizer Ω) ∘ s) t :=
          (QuotientGroup.continuous_mk.continuousAt.comp hs.continuousAt)
        exact (hmf.congr es).continuousWithinAt }
  refine ⟨W,⟨e,L,hL,1,?_,hreg'⟩,hn.image f⟩
  intro q
  rw [one_smul]
  rfl

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma moreSheets (S : Sheet A Ω W) (hn : S.e.source.Nonempty)
    (q : G ⧸ A.stabilizer Ω) : ∃ T : Sheet A Ω W, q ∈ T.e.source := by
  obtain ⟨p,hp⟩ := hn
  let g := rep p * (rep q)⁻¹
  have hg : g • q = p := by
    have heq : g • q = project (A.stabilizer Ω) (g * rep q) :=
      congrArg (fun x => g • x) (project_rep q).symm
    rw [heq, show g * rep q = rep p from inv_mul_cancel_right _ _,project_rep]
  let a : (G ⧸ A.stabilizer Ω) ≃ₜ (G ⧸ A.stabilizer Ω) := Homeomorph.smul g
  let e := a.transOpenPartialHomeomorph S.e
  refine ⟨⟨e,S.L,S.finite,S.byGroup * g,?_,?_⟩,?_⟩
  · intro x
    rw [mul_smul]
    exact S.coord (g • x)
  · intro t ht
    have hm : t ∈ S.e.target := ht
    obtain ⟨f,hf,ef⟩ := S.reg t hm
    refine ⟨fun u => g⁻¹ * f u,contMDiffAt_const.mul hf,?_⟩
    filter_upwards [ef] with u hu
    exact congrArg (fun x => g⁻¹ • x) hu
  · change g • q ∈ S.e.source
    rwa [hg]

include h he in
private lemma chartProjection (S : Sheet A Ω W) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (S.e ∘ project (A.stabilizer Ω)) := by
  let p := project (A.stabilizer Ω)
  have eq : S.e ∘ p = fun g => S.L (read A Ω (S.byGroup • p g)) :=
    funext fun g => S.coord (p g)
  rw [eq]
  apply finiteSmooth S.L S.finite
  intro i
  simp only [read_smul]
  exact read_smooth A h he _

include h he in
private lemma transition (S T : Sheet A Ω W) (t : W) (ht : t ∈ S.e.target) :
    ContDiffAt ℝ ∞ (T.e ∘ S.e.symm) t := by
  obtain ⟨s,hs,es⟩ := S.reg t ht
  apply (((chartProjection A h he T (s t)).comp t hs).contDiffAt).congr_of_eventuallyEq
  filter_upwards [es] with x hx
  simp only [Function.comp_apply,hx]

include h he in
private lemma separates (S : Sheet A Ω W) (t : W) (ht : t ∈ S.e.target) (v : W)
    (hz : ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom → ∀ a b,
      fderiv ℝ (fun x : W => A.orbit Ω (rep (S.e.symm x)) c z a b) t v = 0) :
    v = 0 := by
  let F := fun x => read A Ω (S.byGroup • S.e.symm x)
  apply finiteImmersion S.L S.finite (F := F) t v
  · filter_upwards [S.e.open_target.mem_nhds ht] with x hx
    exact (S.coord _).symm.trans (S.e.right_inv hx)
  · intro i
    simp only [F,read_smul]
    exact (regular_read A h he (S.reg t ht) _).differentiableAt (by simp)
  · rintro ⟨c,z,a,b⟩
    simp only [F,read_smul]
    let d := move (A.back S.byGroup) c
    by_cases hx : z ∈ d.dom
    · exact hz d z hx a b
    · have heq : (fun x : W => read A Ω (S.e.symm x) (d,z,a,b)) =
          (fun _ => (0 : ℝ)) := by
        funext x
        change Ω (move (A.back (rep (S.e.symm x))) d) z a b = 0
        rw [(h.1 (move (A.back (rep (S.e.symm x))) d)).2.1 z hx]
        rfl
      change fderiv ℝ (fun x : W => read A Ω (S.e.symm x) (d,z,a,b)) t v = 0
      rw [heq,fderiv_const_apply]
      rfl

omit [IsTopologicalGroup G] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private lemma smoothAction {K : Subgroup G} [ChartedSpace W (G ⧸ K)]
    (proj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (project K))
    (lift : ∀ q : G ⧸ K, ∃ s : (G ⧸ K) → G,
      ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ s q ∧ ∀ᶠ x in 𝓝 q, project K (s x) = x) :
    ContMDiff ((𝓘(ℝ,E)).prod 𝓘(ℝ,W)) 𝓘(ℝ,W) ∞
      (fun x : G × (G ⧸ K) => x.1 • x.2) := by
  intro p
  obtain ⟨s,hs,es⟩ := lift p.2
  have hmul : ContMDiffAt ((𝓘(ℝ,E)).prod 𝓘(ℝ,W)) 𝓘(ℝ,E) ∞
      (fun x : G × (G ⧸ K) => x.1 * s x.2) p :=
    contMDiffAt_fst.mul (hs.comp p contMDiffAt_snd)
  apply ((proj _).comp p hmul).congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto p).eventually es] with x hx
  exact congrArg (fun y => x.1 • y) hx.symm

include h he in
private theorem assemble (S : Sheet A Ω W) (hn : S.e.source.Nonempty) :
    ∃ _ : ChartedSpace W (G ⧸ A.stabilizer Ω),
      IsManifold 𝓘(ℝ,W) ∞ (G ⧸ A.stabilizer Ω) ∧ SmoothOrbitQuotient A Ω W := by
  choose T hT using moreSheets A S hn
  let : ChartedSpace W (G ⧸ A.stabilizer Ω) :=
    { atlas := range (fun q => (T q).e)
      chartAt := fun q => (T q).e
      mem_chart_source := hT
      chart_mem_atlas := fun q => ⟨q,rfl⟩ }
  have man : IsManifold 𝓘(ℝ,W) ∞ (G ⧸ A.stabilizer Ω) := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨q,rfl⟩ ⟨r,rfl⟩ t ht
    exact (transition A h he (T q) (T r) t ht.1.1).contDiffWithinAt
  have proj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (project (A.stabilizer Ω)) := by
    intro g
    exact contMDiffAt_iff_target.mpr ⟨QuotientGroup.continuous_mk.continuousAt,
      chartProjection A h he (T (project (A.stabilizer Ω) g)) g⟩
  have lift : ∀ q : G ⧸ A.stabilizer Ω, ∃ s : (G ⧸ A.stabilizer Ω) → G,
      ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ s q ∧
        ∀ᶠ x in 𝓝 q, project (A.stabilizer Ω) (s x) = x := by
    intro q
    let e := (T q).e
    obtain ⟨s,hs,es⟩ := (T q).reg _ (e.map_source (hT q))
    have hc : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ e q := contMDiffAt_extChartAt
    refine ⟨s ∘ e,hs.comp q hc,?_⟩
    filter_upwards [hc.continuousAt.eventually es,e.open_source.mem_nhds (hT q)]
      with x hx hx'
    exact hx.trans (e.left_inv hx')
  refine ⟨inferInstance,man,proj,smoothAction proj lift,lift,?_⟩
  intro q
  exact separates A h he (T q) _ ((T q).e.map_source (hT q))

end QuotientCharts

open QuotientCharts in
/-- Smooth structure on the actual quotient by the stabilizer. The
identity chart of the group is taken in the given Lie group atlas. -/
theorem exists_smoothOrbitQuotient [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    (A : HolAction P n Y) {Ω : Forms n Y} (h : Kahler Ω)
    (he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (1 : G))
    (hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e.symm P.e.target) :
    ∃ (W : Submodule ℝ E) (_ : ChartedSpace W (G ⧸ A.stabilizer Ω)),
      IsManifold 𝓘(ℝ,W) ∞ (G ⧸ A.stabilizer Ω) ∧ SmoothOrbitQuotient A Ω W := by
  obtain ⟨W,S,hn⟩ := oneSheet A h he hi
  exact ⟨W,assemble A h he S hn⟩

open IsManifold in
theorem smoothOrbitQuotient_of_atlas [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    (A : HolAction P n Y) {Ω : Forms n Y} (h : Kahler Ω)
    (hatlas : P.e ∈ maximalAtlas 𝓘(ℝ,E) ∞ G) :
    ∃ (W : Submodule ℝ E) (_ : ChartedSpace W (G ⧸ A.stabilizer Ω)),
      IsManifold 𝓘(ℝ,W) ∞ (G ⧸ A.stabilizer Ω) ∧ SmoothOrbitQuotient A Ω W :=
  exists_smoothOrbitQuotient A h (contMDiffAt_of_mem_maximalAtlas hatlas P.one_mem)
    (contMDiffOn_symm_of_mem_maximalAtlas hatlas)

open QuotientCharts in
theorem HolAction.orbit_coefficient_smooth [LieGroup 𝓘(ℝ,E) ∞ G]
    (A : HolAction P n Y) {Ω : Forms n Y} (h : Kahler Ω)
    (he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (1 : G))
    (c : Patch n Y) (z a b : Coord n) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun g => A.orbit Ω g c z a b) := by
  simpa only [read_project] using read_smooth A h he (c,z,a,b)

open QuotientCharts in
theorem SmoothOrbitQuotient.coefficient_smooth [LieGroup 𝓘(ℝ,E) ∞ G]
    {A : HolAction P n Y} {Ω : Forms n Y} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (G ⧸ A.stabilizer Ω)]
    (Q : SmoothOrbitQuotient A Ω W) (h : Kahler Ω)
    (he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (1 : G))
    (c : Patch n Y) (z a b : Coord n) :
    ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,ℝ) ∞
      (fun q : G ⧸ A.stabilizer Ω => A.orbit Ω (rep q) c z a b) := by
  intro q
  obtain ⟨s,hs,es⟩ := Q.lift q
  apply ((read_smooth A h he (c,z,a,b) _).comp q hs).congr_of_eventuallyEq
  filter_upwards [es] with t ht
  simp only [Function.comp_apply,ht]
  rfl


/-- A smooth family of cosets gives a jointly smooth family of
pulled-back metrics in every spatial patch. -/
theorem SmoothOrbitQuotient.joint [LieGroup 𝓘(ℝ,E) ∞ G]
    {A : HolAction P n Y} {Ω : Forms n Y} {W D : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (G ⧸ A.stabilizer Ω)]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (Q : SmoothOrbitQuotient A Ω W) (h : Kahler Ω)
    (he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (1 : G))
    {p : D → G ⧸ A.stabilizer Ω} {x : D}
    (hp : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,W) ∞ p x)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    ContDiffAt ℝ ∞ (fun t : D × Coord n =>
      A.orbit Ω (rep (p t.1)) c t.2 a b) (x,z) := by
  obtain ⟨s,hs,es⟩ := Q.lift (p x)
  let g := s (p x)
  let α : D → G := fun y => g⁻¹ * s (p y)
  have hα : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ α x :=
    contMDiffAt_const.mul (hs.comp x hp)
  have h0 : α x = 1 := inv_mul_cancel _
  let ψ := fun w : D × Coord n => (P.e (α w.1),w.2)
  have hh : ContDiffAt ℝ ∞ (P.e ∘ α) x := (he.comp_of_eq hα h0).contDiffAt
  have hψ : ContDiffAt ℝ ∞ ψ (x,z) :=
    (hh.comp (x,z) contDiffAt_fst).prodMk contDiffAt_snd
  let d := move (A.back g) c
  have hT : ContDiffAt ℝ ∞
      (fun u : E × Coord n => A.orbit Ω (P.e.symm u.1) d u.2 a b) (ψ (x,z)) := by
    simp only [ψ,h0,P.centre]
    exact A.coefficient_smooth h d z hz a b
  apply (hT.comp _ hψ).congr_of_eventuallyEq
  have hfst : Tendsto Prod.fst (𝓝 (x,z)) (𝓝 x) := continuousAt_fst
  have hmem : α x ∈ P.e.source := h0.symm ▸ P.one_mem
  filter_upwards [hfst.eventually (hp.continuousAt.eventually es),
    hfst.eventually (hα.continuousAt (P.e.open_source.mem_nhds hmem))] with t ht ht'
  have hq := A.orbit_project ((project_rep (p t.1)).trans ht.symm)
  simp only [Function.comp_apply,ψ,hq,P.e.left_inv ht']
  change _ = pull (A.back g) (A.orbit Ω (α t.1)) c t.2 a b
  rw [← A.orbit_mul,show g * α t.1 = s (p t.1) from mul_inv_cancel_left _ _]

/-- Closedness uses only continuity of the ordinary tensor evaluations. -/
theorem HolAction.stabilizer_isClosed [LieGroup 𝓘(ℝ,E) ∞ G]
    (A : HolAction P n Y) {Ω : Forms n Y} (h : Kahler Ω)
    (he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (1 : G)) :
    IsClosed (A.stabilizer Ω : Set G) := by
  have heq : (A.stabilizer Ω : Set G) = {g | ∀ c z a b, A.orbit Ω g c z a b = Ω c z a b} := by
    ext g
    change A.orbit Ω g = Ω ↔ _
    constructor
    · intro e c z a b
      rw [e]
    · intro e
      funext c z
      ext a b
      exact e c z a b
  rw [heq]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun c => isClosed_iInter fun z =>
    isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (A.orbit_coefficient_smooth h he c z a b).continuous continuous_const

namespace QuotientCharts
open OrbitCharts OrbitControl OrbitLimits
open TopologicalSpace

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

omit [ChartedSpace E G] in
private theorem closedOrbit [ConnectedSpace G] (A : HolAction P n Y)
    {Ω η : Forms n Y} (h : H0 η Ω) :
    letI : TopologicalSpace (MabuchiSpace η) := mabuchiPatchTopology η
    IsClosedMap (A.j h ∘ project (A.stabilizer Ω)) := by
  let : TopologicalSpace (MabuchiSpace η) := mabuchiPatchTopology η
  let : IsManifold 𝓘(ℂ,Coord n) ⊤ Y := analyticAtlas
  let a := A.j h ∘ project (A.stabilizer Ω)
  let r := A.back
  let w : MabuchiSpace η := ⟨Ω,h⟩
  intro F hF
  apply isClosed_of_closure_subset
  intro τ hτ
  let m : ↥F → MabuchiSpace η × ((Y → Y) × (Y → Y)) :=
    fun i => (a i.val,(r i.val).e,(r i.val).e.symm)
  have hinc : a '' F ⊆ Prod.fst '' closure (Set.range m) := by
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨m ⟨g,hg⟩,subset_closure ⟨⟨g,hg⟩,rfl⟩,rfl⟩
  have hproj : τ ∈ Prod.fst '' closure (Set.range m) :=
    closure_minimal hinc (isClosedMap_fst_of_compactSpace _ isClosed_closure) hτ
  obtain ⟨⟨ξ,b,c⟩,hp,he⟩ := hproj
  change ξ = τ at he
  subst ξ
  let l := comap m (𝓝 (τ,b,c))
  have : l.NeBot := by
    constructor
    intro hbot
    have he : (∅ : Set ↥F) ∈ l := by rw [hbot]; exact mem_bot
    obtain ⟨S,hS,hSm⟩ := he
    obtain ⟨_,hs,⟨i,rfl⟩⟩ := mem_closure_iff_nhds.mp hp S hS
    exact hSm (show i ∈ m ⁻¹' S from hs)
  have hm : Tendsto m l (𝓝 (τ,b,c)) := tendsto_comap
  have ha : Tendsto (fun i : ↥F => a i.val) l (𝓝 τ) :=
    (continuous_fst.tendsto (τ,b,c)).comp hm
  have hbc := (continuous_snd.tendsto (τ,b,c)).comp hm
  have hb (x : Y) : Tendsto (fun i : ↥F => (r i.val).e x) l (𝓝 (b x)) :=
    tendsto_pi_nhds.mp ((continuous_fst.tendsto (b,c)).comp hbc) x
  have hc (x : Y) : Tendsto (fun i : ↥F => (r i.val).e.symm x) l (𝓝 (c x)) :=
    tendsto_pi_nhds.mp ((continuous_snd.tendsto (b,c)).comp hbc) x
  let f : ↥F → Bihol n Y := fun i => r i.val
  let k : ↥F → Bihol n Y := fun i => reverseBihol (f i)
  have hback (i : ↥F) : (a i.val).val = pull (f i) w.val := A.j_project h i.val
  have hforward (i : ↥F) : w.val = pull (k i) (a i.val).val := by
    rw [hback]
    exact (pull_reverse (k i) w.val).symm
  have hB := jointEvaluation f b (fun _ : ↥F => w) (fun i => a i.val) w τ
    hback hb tendsto_const_nhds ha
  have hC := jointEvaluation k c (fun i : ↥F => a i.val) (fun _ => w) τ w
    hforward hc ha tendsto_const_nhds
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
  have hz : AutZero d := by
    let S := insert (underlyingMap d) (Set.range acting)
    have hs : IsPreconnected S := (isPreconnected_range A.embedding.continuous).subset_closure
      (Set.subset_insert _ _) (Set.insert_subset hm subset_closure)
    refine ⟨S,hs,?_,?_,Set.mem_insert _ _⟩
    · rintro _ (rfl|⟨v,rfl⟩)
      · exact ⟨d,rfl⟩
      · exact ⟨A.back v,rfl⟩
    · refine Set.mem_insert_of_mem _ ⟨1,?_⟩
      exact ContinuousMap.ext A.one
  obtain ⟨u,hu⟩ := A.closed d hz hm
  have hg : Tendsto g l (𝓝 u) := by
    have he : acting u = underlyingMap d :=
      ContinuousMap.ext (fun y => congrArg (fun q : Y ≃ₜ Y => q y) hu)
    apply A.embedding.tendsto_nhds_iff.mpr
    change Tendsto (acting ∘ g) l (𝓝 (acting u))
    rw [he]
    exact hd
  have huF : u ∈ F := hF.mem_of_tendsto hg (Eventually.of_forall fun i => i.property)
  have hca : Continuous a := continuousPull A.back A.joint w a (A.j_project h)
  exact ⟨u,huF,uniqueLimit (fun i : ↥F => a i.val) (a u) τ ((hca.tendsto u).comp hg) ha⟩
end QuotientCharts

omit [ChartedSpace E G] in
open QuotientCharts in
/-- Closed embedding for the full smooth patch topology. The connected
group acts on a compact complex manifold which can be disconnected. -/
theorem HolAction.j_isClosedEmbedding [ConnectedSpace G]
    (A : HolAction P n Y) {Ω η : Forms n Y} (h : H0 η Ω) :
    letI : TopologicalSpace (MabuchiSpace η) := mabuchiPatchTopology η
    Topology.IsClosedEmbedding (A.j h) := by
  let : TopologicalSpace (MabuchiSpace η) := mabuchiPatchTopology η
  have hc : Continuous (A.j h) := by
    apply (QuotientGroup.isQuotientMap_mk (A.stabilizer Ω)).continuous_iff.mpr
    exact OrbitCharts.continuousPull A.back A.joint (⟨Ω,h⟩ : MabuchiSpace η)
      _ (A.j_project h)
  have inj : Function.Injective (A.j h) := by
    intro q r he
    apply read_injective A Ω
    funext i
    exact congrArg (fun m : MabuchiSpace η => m.val i.1 i.2.1 i.2.2.1 i.2.2.2) he
  have hclosed : IsClosedMap (A.j h) := by
    intro T hT
    let p := project (A.stabilizer Ω)
    have eq : A.j h '' T = (A.j h ∘ p) '' (p ⁻¹' T) := by
      rw [image_comp, image_preimage_eq _ (show Function.Surjective p from
        fun q => ⟨rep q,project_rep _⟩)]
    rw [eq]
    exact closedOrbit A h _ (hT.preimage QuotientGroup.continuous_mk)
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hc inj hclosed

omit [ChartedSpace E G] in
theorem HolAction.j_isEmbedding [ConnectedSpace G]
    (A : HolAction P n Y) {Ω η : Forms n Y} (h : H0 η Ω) :
    letI : TopologicalSpace (MabuchiSpace η) := mabuchiPatchTopology η
    Topology.IsEmbedding (A.j h) := by
  let : TopologicalSpace (MabuchiSpace η) := mabuchiPatchTopology η
  exact (A.j_isClosedEmbedding h).isEmbedding

end ComplexFiberBundle.Geometry.Mabuchi.Orbit

