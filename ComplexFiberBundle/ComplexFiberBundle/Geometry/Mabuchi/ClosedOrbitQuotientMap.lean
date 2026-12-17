import ComplexFiberBundle.Geometry.Mabuchi.OrbitMetricControl
import ComplexFiberBundle.Geometry.Mabuchi.AutZeroPreservesKahlerClass
import Mathlib.Topology.Algebra.Group.Quotient

noncomputable section

open Filter TopologicalSpace
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
  (Diffeos smoothTopology automorphisms autZero autIdentity)
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
  (Coord Patch Forms Bihol MabuchiSpace pull reverseBihol)

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Source: Harmonic maps to (H₀,g_{L²}), proof of Lemma 5.26, line 2205.
We use the compact-open topology of holomorphic automorphisms and the
smooth topology on the patch coefficients of H₀. The closed subgroup is
represented by its actual diffeomorphisms. The proof below establishes
the topological quotient assertion, without a smooth embedding claim. -/

namespace ClosedOrbit

open OrbitLimits OrbitCharts OrbitControl

/-- Compact-open topology of a family of self-maps. -/
def mapTopology {A Y : Type} [TopologicalSpace Y] (e : A → Y → Y) :
    TopologicalSpace A :=
  TopologicalSpace.generateFrom {W | ∃ K V : Set Y, IsCompact K ∧ IsOpen V ∧
    W = {a | ∀ y ∈ K, e a y ∈ V}}

private theorem evaluation {A Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] (e : A → Y → Y) (he : ∀ a, Continuous (e a)) :
    letI : TopologicalSpace A := mapTopology e
    Continuous (fun t : A × Y => e t.1 t.2) := by
  letI : TopologicalSpace A := mapTopology e
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨a,y⟩ S hS
  obtain ⟨V,hVS,hV,hv⟩ := mem_nhds_iff.mp hS
  have hy : e a ⁻¹' V ∈ 𝓝 y := (he a).continuousAt (hV.mem_nhds hv)
  obtain ⟨K,hK,hKc,hKv⟩ := exists_mem_nhds_isClosed_subset hy
  have ho : IsOpen {b | ∀ z ∈ K, e b z ∈ V} :=
    TopologicalSpace.GenerateOpen.basic _ ⟨K,V,hKc.isCompact,hV,rfl⟩
  have hu : a ∈ {b | ∀ z ∈ K, e b z ∈ V} := fun _ hz => hKv hz
  change {p : A × Y | e p.1 p.2 ∈ S} ∈ 𝓝 (a,y)
  rw [nhds_prod_eq]
  exact mem_of_superset (rectangle (ho.mem_nhds hu) hK)
    (fun p hp => hVS (hp.1 _ hp.2))

private theorem mapLimit {ι A Y : Type} [TopologicalSpace Y] {l : Filter ι}
    (e : A → Y → Y) (u : ι → A) (a : A)
    (h : ∀ y, Tendsto (fun p : ι × Y => e (u p.1) p.2) (l ×ˢ 𝓝 y) (𝓝 (e a y))) :
    letI : TopologicalSpace A := mapTopology e
    Tendsto u l (𝓝 a) := by
  letI : TopologicalSpace A := mapTopology e
  let B : Set (Set A) := {W | ∃ K V : Set Y, IsCompact K ∧ IsOpen V ∧
    W = {b | ∀ y ∈ K, e b y ∈ V}}
  have aux (W : Set A) (hw : TopologicalSpace.GenerateOpen B W) :
      a ∈ W → ∀ᶠ i in l, u i ∈ W := by
    induction hw with
    | basic W hw =>
      obtain ⟨K,V,hK,hV,rfl⟩ := hw
      intro ha
      exact tube hK (fun i y => e (u i) y ∈ V)
        (fun y hy => h y (hV.mem_nhds (ha y hy)))
    | univ => exact fun _ => Eventually.of_forall fun _ => Set.mem_univ _
    | inter U V _ _ hu hv =>
      intro ha
      exact (hu ha.1).and (hv ha.2)
    | sUnion S _ ih =>
      rintro ⟨W,hW,ha⟩
      exact (ih W hW ha).mono fun _ hi => ⟨W,hW,hi⟩
  intro S hS
  obtain ⟨W,hW,ho,ha⟩ := mem_nhds_iff.mp hS
  exact (aux W ho ha).mono fun _ hi => hW hi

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

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] [T2Space Y] [SecondCountableTopology Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

section Periods

open MeasureTheory
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
  (H0 Kahler CubicalCocycle Tile)

/-- The common real class in the identification of H₀ at line 2160.
The square uses both parameters in their original order. Its boundary
has the signed differences of the two s-faces minus those of the two
t-faces, in accordance with the ordered tangent vectors in the integral. -/
theorem h0_iff_orientedPeriods (w0 w : Forms n Y) :
    H0 w0 w ↔
      let J := Set.Icc (0 : ℝ) 1
      let μ := (volume : Measure ℝ).restrict J
      let pairing (u : Forms n Y) (c : CubicalCocycle Y) : Prop :=
        ∀ (k : ℕ) (a : Fin k → ℝ) (T : Fin k → Tile n Y),
          let σ (i : Fin k) (s t : ℝ) := (T i).chart.param ((T i).param (s,t))
          (∀ b : (↥J → Y) → ℝ,
            (∑ i, a i *
              ((b (fun t => σ i 1 t.val) - b (fun t => σ i 0 t.val)) -
                (b (fun s => σ i s.val 1) - b (fun s => σ i s.val 0)))) = 0) →
          (∑ i, a i * (∫ s, (∫ t,
            u (T i).chart ((T i).param (s,t))
              (fderiv ℝ (T i).param (s,t) (1,0))
              (fderiv ℝ (T i).param (s,t) (0,1)) ∂μ) ∂μ)) =
            ∑ i, a i * c.val (fun p => σ i p.1.val p.2.val)
      Kahler w0 ∧ Kahler w ∧
        ∃ c : CubicalCocycle Y, pairing w0 c ∧ pairing w c :=
  Iff.rfl

end Periods

private theorem holomorphicLimit {ι : Type} {l : Filter ι} [l.NeBot]
    (a : ι → Bihol n Y) (g : Y → Y)
    (h : ∀ x, Tendsto (fun p : ι × Y => (a p.1).e p.2)
      (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    MDifferentiable 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) g := by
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

/-- Compact-open automorphism topology, as in the period presentation
of the identity component. -/
def automorphismTopology (n : ℕ) (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] : TopologicalSpace (Bihol n Y) :=
  mapTopology (fun a : Bihol n Y => a.e)

def smoothRepresentative (a : ↥(automorphisms (mabuchiManifold n Y))) : Bihol n Y :=
  ⟨{ toEquiv := a.val.val
     continuous_toFun := a.property.1.continuous
     continuous_invFun := a.property.2.continuous },a.property.1,a.property.2⟩

def identityComponent (n : ℕ) (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
    [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y] : Set (Bihol n Y) :=
  letI : TopologicalSpace (Bihol n Y) := automorphismTopology n Y
  connectedComponent (smoothRepresentative (autIdentity (mabuchiManifold n Y)))

variable (G : Subgroup (Diffeos (mabuchiManifold n Y)))
    (hsub : (G : Set (Diffeos (mabuchiManifold n Y))) ⊆ autZero (mabuchiManifold n Y))

def representative (g : ↥G) : Bihol n Y :=
  biholOfAutZero n Y g.val (hsub g.property)

def groupTopology : TopologicalSpace ↥G :=
  mapTopology (fun g : ↥G => (representative G hsub g).e)

private theorem bihol_ext {a b : Bihol n Y} (h : ∀ y, a.e y = b.e y) : a = b := by
  cases a with
  | mk e he hi =>
    cases b with
    | mk d hd hj =>
      have heq : e = d := Homeomorph.ext h
      subst d
      rfl

/-- The smooth identity component maps into the compact-open identity
component. This allows closedness to be imposed relative to Aut₀. -/
private theorem representative_mem (g : ↥G) :
    representative G hsub g ∈ identityComponent n Y := by
  let M := mabuchiManifold n Y
  letI : TopologicalSpace (Diffeos M) := smoothTopology M
  letI : TopologicalSpace (Bihol n Y) := automorphismTopology n Y
  have hc : Continuous (smoothRepresentative : ↥(automorphisms M) → Bihol n Y) := by
    refine continuous_generateFrom_iff.mpr ?_
    rintro W ⟨K,V,hK,hV,rfl⟩
    apply SpatialJets.compactTestOpen K hK
    intro a ha x hx
    exact (AutCharts.continuous_act (n := n) (Y := Y)).continuousAt
      (hV.mem_nhds (ha x hx))
  obtain ⟨a,ha,he⟩ := hsub g.property
  have heq : smoothRepresentative a = representative G hsub g := by
    apply bihol_ext
    intro y
    exact congrArg (fun d : Diffeos M => d.val y) he
  have hp : IsPreconnected (connectedComponent (autIdentity M)) :=
    isPreconnected_connectedComponent
  have him := hp.image smoothRepresentative hc.continuousOn
  have hi : smoothRepresentative (autIdentity M) ∈
      smoothRepresentative '' connectedComponent (autIdentity M) :=
    ⟨_,mem_connectedComponent,rfl⟩
  exact him.subset_connectedComponent hi ⟨a,ha,heq⟩

/-- The actual inverse pullback, with class membership supplied by the
identity-component preservation theorem. -/
def orbit {w0 : Forms n Y} (w : MabuchiSpace w0) (g : ↥G) : MabuchiSpace w0 :=
  ⟨pull (representative G hsub g⁻¹) w.val,
    autZeroPreservesKahlerClass n Y w0 w.val w.property (g⁻¹).val (hsub (g⁻¹).property)⟩

private theorem continuousOrbit {w0 : Forms n Y} (w : MabuchiSpace w0) :
    letI : TopologicalSpace ↥G := groupTopology G hsub
    letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
    Continuous (orbit G hsub w) := by
  letI : TopologicalSpace ↥G := groupTopology G hsub
  letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
  let e (g : ↥G) : Y → Y := (representative G hsub g).e
  have hc : Continuous (fun t : ↥G × Y => e t.1 t.2) :=
    evaluation e (fun g => (representative G hsub g).e.continuous)
  have hi : Continuous (fun t : ↥G × Y => e t.1⁻¹ t.2) := by
    refine continuous_iff_isClosed.mpr ?_
    intro C hC
    let S : Set ((↥G × Y) × Y) := {t | t.2 ∈ C ∧ e t.1.1 t.2 = t.1.2}
    have he : Continuous (fun t : (↥G × Y) × Y => e t.1.1 t.2) :=
      hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hs : IsClosed S := (hC.preimage continuous_snd).inter
      (isClosed_eq he (continuous_snd.comp continuous_fst))
    have hset : (fun t : ↥G × Y => e t.1⁻¹ t.2) ⁻¹' C = Prod.fst '' S := by
      ext t
      constructor
      · intro h
        exact ⟨(t,e t.1⁻¹ t.2),⟨h,t.1.val.val.apply_symm_apply t.2⟩,rfl⟩
      · rintro ⟨⟨q,y⟩,⟨hy,heq⟩,hq⟩
        change q = t at hq
        subst q
        change t.1.val.val y = t.2 at heq
        change t.1.val.val.symm t.2 ∈ C
        rw [← heq,Equiv.symm_apply_apply]
        exact hy
    rw [hset]
    exact isClosedMap_fst_of_compactSpace S hs
  exact continuousPull (fun g : ↥G => representative G hsub g⁻¹) hi w
    (orbit G hsub w) (fun _ => rfl)

/-- The projection from a compact product of spaces of pointwise maps
provides simultaneous limits of the forward and inverse maps. The metric
control lemma upgrades both limits to compact-open convergence. -/
private theorem closedOrbit
    (hclosed : letI : TopologicalSpace (Bihol n Y) := automorphismTopology n Y
      IsClosed ((Subtype.val : ↥(identityComponent n Y) → Bihol n Y) ⁻¹'
        Set.range (representative G hsub)))
    {w0 : Forms n Y} (w : MabuchiSpace w0) :
    letI : TopologicalSpace ↥G := groupTopology G hsub
    letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
    IsClosedMap (orbit G hsub w) := by
  letI : TopologicalSpace ↥G := groupTopology G hsub
  letI : TopologicalSpace (Bihol n Y) := automorphismTopology n Y
  letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
  let a := orbit G hsub w
  let r := representative G hsub
  intro F hF
  apply isClosed_of_closure_subset
  intro η hη
  let m : ↥F → MabuchiSpace w0 × ((Y → Y) × (Y → Y)) :=
    fun i => (a i.val,(r i.val).e,(r i.val).e.symm)
  have hinc : a '' F ⊆ Prod.fst '' closure (Set.range m) := by
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨m ⟨g,hg⟩,subset_closure ⟨⟨g,hg⟩,rfl⟩,rfl⟩
  have hproj : η ∈ Prod.fst '' closure (Set.range m) :=
    closure_minimal hinc (isClosedMap_fst_of_compactSpace _ isClosed_closure) hη
  obtain ⟨⟨ξ,b,c⟩,hp,he⟩ := hproj
  change ξ = η at he
  subst ξ
  let l := comap m (𝓝 (η,b,c))
  haveI : l.NeBot := by
    constructor
    intro hbot
    have he : (∅ : Set ↥F) ∈ l := by rw [hbot]; exact mem_bot
    obtain ⟨S,hS,hSm⟩ := he
    obtain ⟨_,hs,⟨i,rfl⟩⟩ := mem_closure_iff_nhds.mp hp S hS
    exact hSm (show i ∈ m ⁻¹' S from hs)
  have hm : Tendsto m l (𝓝 (η,b,c)) := tendsto_comap
  have ha : Tendsto (fun i : ↥F => a i.val) l (𝓝 η) :=
    (continuous_fst.tendsto (η,b,c)).comp hm
  have hbc := (continuous_snd.tendsto (η,b,c)).comp hm
  have hb (x : Y) : Tendsto (fun i : ↥F => (r i.val).e x) l (𝓝 (b x)) :=
    tendsto_pi_nhds.mp ((continuous_fst.tendsto (b,c)).comp hbc) x
  have hc (x : Y) : Tendsto (fun i : ↥F => (r i.val).e.symm x) l (𝓝 (c x)) :=
    tendsto_pi_nhds.mp ((continuous_snd.tendsto (b,c)).comp hbc) x
  let f : ↥F → Bihol n Y := fun i => r i.val
  let k : ↥F → Bihol n Y := fun i => reverseBihol (f i)
  have hback (i : ↥F) : (a i.val).val = pull (k i) w.val := rfl
  have hforward (i : ↥F) : w.val = pull (f i) (a i.val).val := by
    rw [hback]
    exact (pull_reverse (f i) w.val).symm
  have hB := jointEvaluation f b (fun i : ↥F => a i.val) (fun _ => w) η w
    hforward hb ha tendsto_const_nhds
  have hC := jointEvaluation k c (fun _ : ↥F => w) (fun i => a i.val) w η
    hback hc tendsto_const_nhds ha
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
  have ht : Tendsto f l (𝓝 d) := mapLimit (fun q : Bihol n Y => q.e) f d hB
  have hcomp : IsClosed (identityComponent n Y) := isClosed_connectedComponent
  have hmem (i : ↥F) : f i ∈ identityComponent n Y :=
    representative_mem G hsub i.val
  have hd : d ∈ identityComponent n Y :=
    hcomp.mem_of_tendsto ht (Eventually.of_forall hmem)
  let v : ↥F → ↥(identityComponent n Y) := fun i => ⟨f i,hmem i⟩
  have hv : Tendsto v l (𝓝 (⟨d,hd⟩ : ↥(identityComponent n Y))) :=
    tendsto_subtype_rng.mpr ht
  have hdm : d ∈ Set.range (representative G hsub) :=
    hclosed.mem_of_tendsto hv (Eventually.of_forall fun i => ⟨i.val,rfl⟩)
  obtain ⟨g,hg⟩ := hdm
  have hgv : Tendsto (fun i : ↥F => i.val) l (𝓝 g) := by
    apply mapLimit (fun q : ↥G => (r q).e)
    intro y
    have hge : (r g).e y = b y := congrArg (fun q : Bihol n Y => q.e y) hg
    rw [hge]
    exact hB y
  have hgF : g ∈ F := hF.mem_of_tendsto hgv (Eventually.of_forall fun i => i.property)
  have ham : Tendsto (fun i : ↥F => a i.val) l (𝓝 (a g)) :=
    (continuousOrbit G hsub w).continuousAt.tendsto.comp hgv
  exact ⟨g,hgF,uniqueLimit (fun i : ↥F => a i.val) (a g) η ham ha⟩

private theorem descend {H X : Type} [Group H] [TopologicalSpace H]
    [TopologicalSpace X] (K : Subgroup H) (a : H → X)
    (ha : Continuous a) (hc : IsClosedMap a)
    (he : ∀ g h : H, a g = a h ↔ g⁻¹*h ∈ K) :
    ∃ b : H ⧸ K → X, (∀ g : H, b (QuotientGroup.mk g) = a g) ∧
      Continuous b ∧ Function.Injective b ∧ IsClosedMap b := by
  let q : H → H ⧸ K := fun g => QuotientGroup.mk g
  have hq (g h : H) : q g = q h ↔ a g = a h := by
    change (g : H ⧸ K) = (h : H ⧸ K) ↔ _
    rw [QuotientGroup.eq,he]
  let b : H ⧸ K → X := Quotient.lift a (by
    intro g h hgh
    exact (hq g h).mp (Quotient.sound hgh))
  have hb (g : H) : b (q g) = a g := rfl
  have hsur : Function.Surjective q := by
    intro x
    refine Quotient.inductionOn x ?_
    intro g
    exact ⟨g,rfl⟩
  have hcont : Continuous q := by
    refine continuous_def.mpr ?_
    intro U hU
    exact hU
  refine ⟨b,hb,?_,?_,?_⟩
  · refine continuous_def.mpr ?_
    intro U hU
    change IsOpen (q ⁻¹' (b ⁻¹' U))
    exact hU.preimage ha
  · intro x y hxy
    obtain ⟨g,rfl⟩ := hsur x
    obtain ⟨h,rfl⟩ := hsur y
    exact (hq g h).mpr hxy
  · intro S hS
    have heq : b '' S = a '' (q ⁻¹' S) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨g,rfl⟩ := hsur y
        exact ⟨g,hy,rfl⟩
      · rintro ⟨g,hg,rfl⟩
        exact ⟨q g,hg,rfl⟩
    rw [heq]
    exact hc _ (hS.preimage hcont)

/-- The stabilizer is given by ordinary pullback. The parameter on its
left-coset space uses inverse pullback. -/
theorem quotientResult
    (hclosed : letI : TopologicalSpace (Bihol n Y) := automorphismTopology n Y
      IsClosed ((Subtype.val : ↥(identityComponent n Y) → Bihol n Y) ⁻¹'
        Set.range (representative G hsub)))
    {w0 : Forms n Y} (w : MabuchiSpace w0) :
    letI : TopologicalSpace ↥G := groupTopology G hsub
    letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
    ∃ K : Subgroup ↥G,
      (∀ g : ↥G, g ∈ K ↔ pull (representative G hsub g) w.val = w.val) ∧
      ∃ b : ↥G ⧸ K → MabuchiSpace w0,
        (∀ g : ↥G, b (QuotientGroup.mk g) = orbit G hsub w g) ∧
        Continuous b ∧ Function.Injective b ∧ IsClosedMap b := by
  letI : TopologicalSpace ↥G := groupTopology G hsub
  letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
  let A (g : ↥G) (u : Forms n Y) := pull (representative G hsub g) u
  have hone (u : Forms n Y) : A 1 u = u := by
    funext c
    have he : moved (representative G hsub 1) c = c := by
      apply Patch.ext
      · rfl
      · rfl
    change pull (representative G hsub 1) u c = u c
    rw [pull_moved,he]
  have hmul (g h : ↥G) (u : Forms n Y) : A (g*h) u = A h (A g u) := by
    funext c
    change pull (representative G hsub (g*h)) u c =
      pull (representative G hsub h) (pull (representative G hsub g) u) c
    rw [pull_moved,pull_moved,pull_moved]
    rfl
  let K : Subgroup ↥G :=
    { carrier := {g | A g w.val = w.val}
      one_mem' := hone w.val
      mul_mem' := by
        intro g h hg hh
        change A g w.val = w.val at hg
        change A h w.val = w.val at hh
        change A (g*h) w.val = w.val
        rw [hmul,hg,hh]
      inv_mem' := by
        intro g hg
        change A g w.val = w.val at hg
        change A g⁻¹ w.val = w.val
        have he := congrArg (A g⁻¹) hg
        rw [← hmul,mul_inv_cancel,hone] at he
        exact he.symm }
  refine ⟨K,fun _ => Iff.rfl,?_⟩
  apply descend K (orbit G hsub w) (continuousOrbit G hsub w)
    (closedOrbit G hsub hclosed w)
  intro g h
  change orbit G hsub w g = orbit G hsub w h ↔ A (g⁻¹*h) w.val = w.val
  rw [hmul]
  constructor
  · intro he
    have he' : A g⁻¹ w.val = A h⁻¹ w.val := congrArg Subtype.val he
    rw [he',← hmul,inv_mul_cancel,hone]
  · intro he
    have he' := congrArg (A h⁻¹) he
    rw [← hmul h h⁻¹,mul_inv_cancel,hone] at he'
    exact Subtype.ext he'

end ClosedOrbit

open ClosedOrbit

/-- For every form in the reference Kähler class, its stabilizer quotient
parametrizes its orbit by a continuous, injective closed map. The topology
on the quotient is the quotient topology of the automorphism subgroup. -/
theorem closedOrbitQuotientMap (n : ℕ) (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
    [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (G : Subgroup (Diffeos (mabuchiManifold n Y)))
    (hsub : (G : Set (Diffeos (mabuchiManifold n Y))) ⊆ autZero (mabuchiManifold n Y))
    (hclosed : letI : TopologicalSpace (Bihol n Y) := automorphismTopology n Y
      IsClosed ((Subtype.val : ↥(identityComponent n Y) → Bihol n Y) ⁻¹'
        Set.range (representative G hsub)))
    (w0 : Forms n Y) (w : MabuchiSpace w0) :
    letI : TopologicalSpace ↥G := groupTopology G hsub
    letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
    ∃ K : Subgroup ↥G,
      (∀ g : ↥G, g ∈ K ↔ pull (representative G hsub g) w.val = w.val) ∧
      ∃ b : ↥G ⧸ K → MabuchiSpace w0,
        (∀ g : ↥G, (b (QuotientGroup.mk g)).val =
          pull (representative G hsub g⁻¹) w.val) ∧
        Continuous b ∧ Function.Injective b ∧ IsClosedMap b := by
  letI : TopologicalSpace ↥G := groupTopology G hsub
  letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
  obtain ⟨K,hK,b,hb,hc,hi,hcl⟩ := quotientResult G hsub hclosed w
  refine ⟨K,hK,b,?_,hc,hi,hcl⟩
  intro g
  exact congrArg Subtype.val (hb g)

end ComplexFiberBundle.Geometry.Mabuchi

end