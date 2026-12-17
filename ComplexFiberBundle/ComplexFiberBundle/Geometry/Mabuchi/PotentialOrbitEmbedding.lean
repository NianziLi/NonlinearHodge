import ComplexFiberBundle.Geometry.Mabuchi.PolarizedGeodesicOrbit
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Metric TopologicalSpace
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.LieChart
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

namespace ComplexFiberBundle.Geometry.Mabuchi.PotentialOrbit

open OrbitCharts OrbitLimits InducedOrbit
open private pullJets from ComplexFiberBundle.Geometry.Mabuchi.OrbitPatchCharts
open private stay localBound from ComplexFiberBundle.Geometry.Mabuchi.OrbitMetricControl
open private analyticAtlas continuousLimit holomorphicLimit from
  ComplexFiberBundle.Geometry.Mabuchi.OrbitSmoothQuotient

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The C-infinity topology of Kähler forms in a fixed potential class,
using all compact subpatches. The class is defined directly by smooth
potentials, with no choice of cochain representative. -/
abbrev potentialPatchTopology (w0 : Forms n Y) : TopologicalSpace (PotentialSpace w0) :=
  TopologicalSpace.generateFrom
    {W | ∃ (c : Patch n Y) (K : Set (Coord n)) (r : ℕ)
      (V : Set (ContinuousMultilinearMap ℝ (fun _ : Fin r => Coord n) (Bilinear n))),
      IsCompact K ∧ K ⊆ c.dom ∧ IsOpen V ∧
      W = {w : PotentialSpace w0 | ∀ z ∈ K, iteratedFDeriv ℝ r (w.val c) z ∈ V}}

/-- Pullback is continuous on any jointly continuous holomorphic family.
The target carries precisely the smooth patch topology used in the
inverse-pullback theorem. -/
theorem continuousPull {P : Type} [TopologicalSpace P] (a : P → Bihol n Y)
    (ha : Continuous (fun t : P × Y => (a t.1).e t.2))
    {w0 : Forms n Y} (w : PotentialSpace w0) (b : P → PotentialSpace w0)
    (hb : ∀ p, (b p).val = pull (a p) w.val) :
    letI : TopologicalSpace (PotentialSpace w0) := potentialPatchTopology w0
    Continuous b := by
  let : TopologicalSpace (PotentialSpace w0) := potentialPatchTopology w0
  refine continuous_generateFrom_iff.mpr ?_
  rintro W ⟨c,K,r,V,hK,hc,hV,rfl⟩
  change IsOpen {p | ∀ z ∈ K, iteratedFDeriv ℝ r ((b p).val c) z ∈ V}
  simp only [hb]
  apply SpatialJets.compactTestOpen K hK
  intro p hp z hz
  exact (pullJets a ha w.property.2.1 c p z (hc hz) r).iterate
    (hV.mem_nhds (hp z hz))

omit [BorelSpace Y] in
private theorem valueOpen {w0 : Forms n Y} (c : Patch n Y)
    (K : Set (Coord n)) (hK : IsCompact K) (hc : K ⊆ c.dom)
    (U : Set (Bilinear n)) (hU : IsOpen U) :
    letI : TopologicalSpace (PotentialSpace w0) := potentialPatchTopology w0
    IsOpen {w : PotentialSpace w0 | ∀ z ∈ K, w.val c z ∈ U} := by
  let : TopologicalSpace (PotentialSpace w0) := potentialPatchTopology w0
  let T := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Coord n) (Bilinear n)
  let ev : T → Bilinear n := fun A => A 0
  have hev : Continuous ev := by
    refine continuous_iff_continuousAt.mpr ?_
    intro A
    refine Metric.continuousAt_iff.mpr ?_
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro B hB
    rw [dist_eq_norm] at hB ⊢
    have hh := (B-A).le_opNorm (0 : Fin 0 → Coord n)
    have hle : ‖ev B - ev A‖ ≤ ‖B-A‖ := by
      simpa [ev] using hh
    exact hle.trans_lt hB
  apply TopologicalSpace.GenerateOpen.basic
  exact ⟨c,K,0,ev ⁻¹' U,hK,hc,hU.preimage hev,rfl⟩

omit [BorelSpace Y] in
theorem valueLimit {ι : Type*} {l : Filter ι} {w0 : Forms n Y}
    (u : ι → PotentialSpace w0) (w : PotentialSpace w0) :
    letI : TopologicalSpace (PotentialSpace w0) := potentialPatchTopology w0
    Tendsto u l (𝓝 w) → ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
      Tendsto (fun p : ι × Coord n => (u p.1).val c p.2)
        (l ×ˢ 𝓝 z) (𝓝 (w.val c z)) := by
  let : TopologicalSpace (PotentialSpace w0) := potentialPatchTopology w0
  intro h c z hz S hS
  obtain ⟨U,hU,ho,hu⟩ := _root_.mem_nhds_iff.mp hS
  have hc : ContinuousAt (w.val c) z :=
    ((w.property.2.1.1 c).1.contDiffAt (c.openDom.mem_nhds hz)).continuousAt
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.openDom.mem_nhds hz) (hc (ho.mem_nhds hu)))
  have hk := valueOpen (w0 := w0) c (closedBall z r) (isCompact_closedBall _ _)
    (fun _ he => (hs he).1) U ho
  have hm : w ∈ {q : PotentialSpace w0 | ∀ y ∈ closedBall z r, q.val c y ∈ U} :=
    fun _ hy => (hs hy).2
  have hu' : {i : ι | ∀ y ∈ closedBall z r, (u i).val c y ∈ U} ∈ l :=
    h (hk.mem_nhds hm)
  change {p : ι × Coord n | (u p.1).val c p.2 ∈ S} ∈ l ×ˢ 𝓝 z
  exact mem_of_superset (rectangle hu' (closedBall_mem_nhds z hr))
    (fun p hp => hU (hp.1 _ hp.2))

omit [BorelSpace Y] in
theorem uniqueLimit {ι : Type*} {l : Filter ι} [l.NeBot] {w0 : Forms n Y}
    (u : ι → PotentialSpace w0) (v w : PotentialSpace w0) :
    letI : TopologicalSpace (PotentialSpace w0) := potentialPatchTopology w0
    Tendsto u l (𝓝 v) → Tendsto u l (𝓝 w) → v = w := by
  let : TopologicalSpace (PotentialSpace w0) := potentialPatchTopology w0
  intro hv hw
  apply Subtype.ext
  funext c z
  by_cases hz : z ∈ c.dom
  · exact tendsto_nhds_unique (valueLimit u v hv c z hz) (valueLimit u w hw c z hz)
  · exact ((v.property.2.1.1 c).2.1 z hz).trans ((w.property.2.1.1 c).2.1 z hz).symm
/-- A pointwise limit of holomorphic metric transporters is a joint
limit when the source and target forms converge smoothly. -/
theorem jointEvaluation [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
    {ι : Type*} {l : Filter ι} {w0 : Forms n Y}
    (a : ι → Bihol n Y) (g : Y → Y)
    (U V : ι → PotentialSpace w0) (u v : PotentialSpace w0)
    (he : ∀ i, (V i).val = pull (a i) (U i).val)
    (hg : ∀ x, Tendsto (fun i => (a i).e x) l (𝓝 (g x))) :
    letI : TopologicalSpace (PotentialSpace w0) := potentialPatchTopology w0
    Tendsto U l (𝓝 u) → Tendsto V l (𝓝 v) → ∀ x,
      Tendsto (fun p : ι × Y => (a p.1).e p.2) (l ×ˢ 𝓝 x) (𝓝 (g x)) := by
  let : TopologicalSpace (PotentialSpace w0) := potentialPatchTopology w0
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

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E}
    [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

def potentialOrbit (A : HolAction P n Y) {Ω : Forms n Y}
    (h : ∀ q, PotentialClass Ω (formOrbit A Ω q))
    (q : G ⧸ A.stabilizer Ω) : PotentialSpace Ω := ⟨formOrbit A Ω q,h q⟩

private theorem project_value (A : HolAction P n Y) {Ω : Forms n Y}
    (h : ∀ q, PotentialClass Ω (formOrbit A Ω q)) (g : G) :
    (potentialOrbit A h (project (A.stabilizer Ω) g)).val = pull (A.back g) Ω :=
  A.orbit_project (project_rep _)

private theorem base_class (A : HolAction P n Y) {Ω : Forms n Y}
    (h : ∀ q, PotentialClass Ω (formOrbit A Ω q)) : PotentialClass Ω Ω := by
  have e := h (project (A.stabilizer Ω) 1)
  have hp : formOrbit A Ω (project (A.stabilizer Ω) 1) = A.orbit Ω 1 := A.orbit_project (project_rep _)
  rwa [hp,A.orbit_one] at e

private theorem closedOrbit [ConnectedSpace G] (A : HolAction P n Y)
    {Ω : Forms n Y} (h : ∀ q, PotentialClass Ω (formOrbit A Ω q)) :
    letI : TopologicalSpace (PotentialSpace Ω) := potentialPatchTopology Ω
    IsClosedMap (potentialOrbit A h ∘ project (A.stabilizer Ω)) := by
  let : TopologicalSpace (PotentialSpace Ω) := potentialPatchTopology Ω
  let : IsManifold 𝓘(ℂ,Coord n) ⊤ Y := analyticAtlas
  let a := potentialOrbit A h ∘ project (A.stabilizer Ω)
  let r := A.back
  let w : PotentialSpace Ω := ⟨Ω,base_class A h⟩
  intro F hF
  apply isClosed_of_closure_subset
  intro τ hτ
  let m : ↥F → PotentialSpace Ω × ((Y → Y) × (Y → Y)) :=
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
  have hback (i : ↥F) : (a i.val).val = pull (f i) w.val := project_value A h i.val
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
  have hca : Continuous a := continuousPull A.back A.joint w a (project_value A h)
  exact ⟨u,huF,uniqueLimit (fun i : ↥F => a i.val) (a u) τ ((hca.tendsto u).comp hg) ha⟩

/-- The actual potential class is the ambient space. The map on the
quotient is the one used in the geodesic and harmonic equations. -/
theorem potentialClosedEmbedding [ConnectedSpace G]
    (A : HolAction P n Y) {Ω : Forms n Y}
    {R : P.RealForm (A.stabilizer Ω)} (hgeom : GeodesicAndHarmonic A Ω R) :
    letI : TopologicalSpace (PotentialSpace Ω) := potentialPatchTopology Ω
    ∃ j : G ⧸ A.stabilizer Ω → PotentialSpace Ω,
      (∀ q, (j q).val = formOrbit A Ω q) ∧ Topology.IsClosedEmbedding j := by
  let : TopologicalSpace (PotentialSpace Ω) := potentialPatchTopology Ω
  obtain ⟨_,_,hinj,_,_,_,h,_⟩ := hgeom
  refine ⟨potentialOrbit A h,fun _ => rfl,?_⟩
  have hc : Continuous (potentialOrbit A h) := by
    apply (QuotientGroup.isQuotientMap_mk (A.stabilizer Ω)).continuous_iff.mpr
    exact continuousPull A.back A.joint (⟨Ω,base_class A h⟩ : PotentialSpace Ω)
      _ (project_value A h)
  have inj : Function.Injective (potentialOrbit A h) := by
    intro q r he

    exact hinj (congrArg Subtype.val he)
  have hclosed : IsClosedMap (potentialOrbit A h) := by
    intro T hT
    let p := project (A.stabilizer Ω)
    have eq : potentialOrbit A h '' T = (potentialOrbit A h ∘ p) '' (p ⁻¹' T) := by
      rw [image_comp, image_preimage_eq _ (show Function.Surjective p from
        fun q => ⟨rep q,project_rep _⟩)]
    rw [eq]
    exact closedOrbit A h _ (hT.preimage QuotientGroup.continuous_mk)
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hc inj hclosed


end ComplexFiberBundle.Geometry.Mabuchi.PotentialOrbit
end
