import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionMorphism
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Subpath
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The path-class cover in Theorem 1.13

A neighborhood of a class contains continuations along all paths in a
small neighborhood of the endpoint. The original fundamental groupoid
acts by inverse precomposition. Restriction to simply connected coordinate
patches makes this a quotient covering map. Initial subpaths connect
each point to the origin and identify the projected path class, giving
simple connectivity of the total space. The covering charts use the
same model as the given complex base.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set Topology CategoryTheory
namespace NonlinearBKNMorphism.Graphs.Suspension
universe u
variable (K : KahlerBase.{u})

def PathCover := K.Cover
namespace PathCover

variable {K}

def endpoint (p : PathCover K) : K.S.carrier := (show K.Cover from p).1.as
def path (p : PathCover K) : Path.Homotopic.Quotient K.s₀.as (endpoint p) :=
  (show K.Cover from p).2

def point {x : K.S.carrier} (δ : Path.Homotopic.Quotient K.s₀.as x) : PathCover K :=
  (⟨⟨x⟩,δ⟩ : K.Cover)

def append (p : PathCover K) {x : K.S.carrier} (δ : Path (endpoint p) x) : PathCover K :=
  point (K := K) ((path p).trans (.mk δ))

theorem append_refl (p : PathCover K) : append p (Path.refl (endpoint p)) = p := by
  rw [append,Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.trans_refl]
  rfl

theorem append_trans (p : PathCover K) {x y : K.S.carrier}
    (δ : Path (endpoint p) x) (η : Path x y) :
    append p (δ.trans η) = append (append p δ) η := by
  rw [append,Path.Homotopic.Quotient.mk_trans,← Path.Homotopic.Quotient.trans_assoc]
  rfl

def sheet (p : PathCover K) (U : Set K.S.carrier) : Set (PathCover K) :=
  {q | ∃ (x : K.S.carrier) (δ : Path (endpoint p) x), range δ ⊆ U ∧ append p δ = q}

theorem mem_sheet {p : PathCover K} {U : Set K.S.carrier} (h : endpoint p ∈ U) :
    p ∈ sheet p U := by
  refine ⟨_,Path.refl _,?_,append_refl p⟩
  rintro _ ⟨t,rfl⟩
  exact h

theorem sheet_mono (p : PathCover K) {U V : Set K.S.carrier} (h : U ⊆ V) :
    sheet p U ⊆ sheet p V := by
  rintro _ ⟨x,δ,hd,rfl⟩
  exact ⟨x,δ,hd.trans h,rfl⟩

instance topology : TopologicalSpace (PathCover K) where
  IsOpen A := ∀ p ∈ A, ∃ U : Set K.S.carrier, IsOpen U ∧ endpoint p ∈ U ∧ sheet p U ⊆ A
  isOpen_univ := fun _ _ ↦ ⟨univ,isOpen_univ,mem_univ _,subset_univ _⟩
  isOpen_inter A B ha hb p h := by
    obtain ⟨U,hu,hp,hA⟩ := ha p h.1
    obtain ⟨V,hv,hq,hB⟩ := hb p h.2
    exact ⟨U ∩ V,hu.inter hv,⟨hp,hq⟩,subset_inter
      ((sheet_mono p inter_subset_left).trans hA) ((sheet_mono p inter_subset_right).trans hB)⟩
  isOpen_sUnion A ha p h := by
    obtain ⟨U,hu,hp⟩ := mem_sUnion.mp h
    obtain ⟨V,hv,hp',hV⟩ := ha U hu p hp
    exact ⟨V,hv,hp',hV.trans (subset_sUnion_of_mem hu)⟩

theorem open_sheet (p : PathCover K) {U : Set K.S.carrier} (h : IsOpen U) :
    IsOpen (sheet p U) := by
  rintro _ ⟨x,δ,hd,rfl⟩
  refine ⟨U,h,hd ⟨1,δ.target⟩,?_⟩
  rintro _ ⟨y,η,he,rfl⟩
  change Path x y at η
  exact ⟨y,δ.trans η,by rw [Path.trans_range]; exact union_subset hd he,append_trans _ _ _⟩

theorem continuous_endpoint : Continuous (endpoint (K := K)) := by
  apply continuous_def.mpr
  intro U h p hp
  refine ⟨U,h,hp,?_⟩
  rintro _ ⟨x,δ,hd,rfl⟩
  exact hd ⟨1,δ.target⟩

theorem small (x : K.S.carrier) :
    ∃ U : Set K.S.carrier, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U := by
  let e := chartAt K.S.model x
  have hx : x ∈ e.source := mem_chart_source _ _
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  let d := e.symm.restrOpen (Metric.ball (e x) r) Metric.isOpen_ball
  have hd : d.source = Metric.ball (e x) r := inter_eq_self_of_subset_right hr'
  have hp : e x ∈ d.source := hd.symm ▸ Metric.mem_ball_self hr
  refine ⟨d.target,d.open_target,?_,?_⟩
  · have h := d.map_source hp
    change e.symm (e x) ∈ d.target at h
    rwa [e.left_inv hx] at h
  · have hc : ContractibleSpace d.source := by
      rw [hd]
      exact (convex_ball _ _).contractibleSpace ⟨_,Metric.mem_ball_self hr⟩
    let _ : ContractibleSpace d.target := d.toHomeomorphSourceTarget.contractibleSpace_iff.mp hc
    exact inferInstanceAs (SimplyConnectedSpace d.target)

theorem same_class {x y : K.S.carrier} {U : Set K.S.carrier} (hU : IsSimplyConnected U)
    (δ η : Path x y) (hδ : range δ ⊆ U) (hη : range η ⊆ U) :
    Path.Homotopic.Quotient.mk δ = .mk η := by
  let _ := hU.simplyConnectedSpace
  let a : U := ⟨x,hδ ⟨0,δ.source⟩⟩
  let b : U := ⟨y,hδ ⟨1,δ.target⟩⟩
  let restrictPath := fun (γ : Path x y) (hγ : range γ ⊆ U) ↦
    (⟨⟨fun t ↦ ⟨γ t,hγ ⟨t,rfl⟩⟩,γ.continuous.subtype_mk _⟩,
      Subtype.ext γ.source,Subtype.ext γ.target⟩ : Path a b)
  have e : Path.Homotopic.Quotient.mk (restrictPath δ hδ) =
      .mk (restrictPath η hη) := Subsingleton.elim _ _
  let i : C(U,K.S.carrier) := ⟨Subtype.val,continuous_subtype_val⟩
  have he := congrArg (fun q : Path.Homotopic.Quotient a b ↦ q.map i) e
  exact he

theorem injOn_sheet (p : PathCover K) {U : Set K.S.carrier} (hU : IsSimplyConnected U) :
    InjOn endpoint (sheet p U) := by
  rintro _ ⟨x,δ,hδ,rfl⟩ _ ⟨y,η,hη,rfl⟩ h
  change x = y at h
  subst y
  rw [append,append,same_class hU δ η hδ hη]

theorem onto (K : KahlerBase.{u}) : Function.Surjective (endpoint (K := K)) := by
  let _ := K.connected
  let _ : LocallyPathConnectedSpace K.S.carrier := ChartedSpace.locallyPathConnectedSpace K.S.model _
  let _ : PathConnectedSpace K.S.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  intro x
  exact ⟨point (K := K) (.mk (PathConnectedSpace.somePath K.s₀.as x)),rfl⟩

theorem open_endpoint : IsOpenMap (endpoint (K := K)) := by
  let _ : LocallyPathConnectedSpace K.S.carrier := ChartedSpace.locallyPathConnectedSpace K.S.model _
  intro A h
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨U,hu,hpu,hA⟩ := h p hp
  apply mem_of_superset ((hu.pathComponentIn (endpoint p)).mem_nhds
    (mem_pathComponentIn_self hpu))
  rintro x ⟨γ,hγ⟩
  exact ⟨append p γ,hA ⟨x,γ,by rintro _ ⟨t,rfl⟩; exact hγ t,rfl⟩,rfl⟩

instance action : MulAction K.PiOne (PathCover K) where
  smul γ p := K.deck γ p
  one_smul p := by
    rcases p with ⟨x,δ⟩
    change (Sigma.mk x (𝟙 _ ≫ δ) : K.Cover) = _
    rw [Category.id_comp]
  mul_smul γ η p := by
    rcases p with ⟨x,δ⟩
    change (Sigma.mk x ((γ.asIso.inv ≫ η.asIso.inv) ≫ δ) : K.Cover) =
      Sigma.mk x (γ.asIso.inv ≫ (η.asIso.inv ≫ δ))
    rw [Category.assoc]

theorem free (γ : K.PiOne) (p : PathCover K) (h : γ • p = p) : γ = 1 := by
  rcases p with ⟨x,δ⟩
  change (Sigma.mk x (γ.asIso.inv ≫ δ) : K.Cover) = ⟨x,δ⟩ at h
  have he : γ.asIso.inv ≫ δ = δ := eq_of_heq (Sigma.mk.inj h).2
  have hi : γ.asIso.inv = 𝟙 _ := (CategoryTheory.cancel_mono δ).mp (by rw [he,Category.id_comp])
  apply CategoryTheory.Aut.ext
  apply CategoryTheory.Iso.ext
  change γ.asIso.hom = 𝟙 _
  simpa [hi] using γ.asIso.inv_hom_id

theorem deck_append (γ : K.PiOne) (p : PathCover K) {x : K.S.carrier}
    (δ : Path (endpoint p) x) : γ • append p δ = append (γ • p) δ := by
  change point (K := K) (Path.Homotopic.Quotient.trans γ.asIso.inv
    ((path p).trans (.mk δ))) = _
  rw [← Path.Homotopic.Quotient.trans_assoc]
  rfl

theorem continuous_deck (γ : K.PiOne) :
    Continuous (fun p : PathCover K ↦ γ • p) := by
  apply continuous_def.mpr
  intro A h p hp
  obtain ⟨U,hu,hp',hA⟩ := h _ hp
  refine ⟨U,hu,hp',?_⟩
  rintro _ ⟨x,δ,hδ,rfl⟩
  exact hA ⟨x,δ,hδ,(deck_append γ p δ).symm⟩

theorem quotientCovering (K : KahlerBase.{u}) :
    IsQuotientCoveringMap (endpoint (K := K)) K.PiOne where
  toIsQuotientMap := open_endpoint.isQuotientMap continuous_endpoint (onto K)
  continuous_const_smul := continuous_deck
  apply_eq_iff_mem_orbit := by
    intro p q
    constructor
    · intro hp
      exact CoverAtlas.transitive hp.symm
    rintro ⟨γ,rfl⟩
    rfl
  disjoint p := by
    obtain ⟨U,hu,hp,hs⟩ := small (endpoint p)
    refine ⟨sheet p U,(open_sheet p hu).mem_nhds (mem_sheet hp),?_⟩
    rintro γ ⟨_,⟨q,hq,rfl⟩,hq'⟩
    exact free γ q (injOn_sheet p hs hq' hq rfl)

open unitInterval

def initial {x : K.S.carrier} (γ : Path K.s₀.as x) (t : I) : Path K.s₀.as (γ t) :=
  (γ.subpath 0 t).cast γ.source.symm rfl

def along {x : K.S.carrier} (γ : Path K.s₀.as x) (t : I) : PathCover K :=
  point (K := K) (.mk (initial γ t))

theorem along_append {x : K.S.carrier} (γ : Path K.s₀.as x) (s t : I) :
    append (along γ s) (γ.subpath s t) = along γ t := by
  have he : Path.Homotopic.Quotient.mk ((γ.subpath 0 s).trans (γ.subpath s t)) =
      .mk (γ.subpath 0 t) :=
    Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath γ 0 s t⟩
  have h := congrArg (fun p ↦ Path.Homotopic.Quotient.cast p γ.source.symm rfl) he
  rw [← Path.Homotopic.Quotient.mk_cast,← Path.Homotopic.Quotient.mk_cast] at h
  change point (K := K) ((Path.Homotopic.Quotient.mk (initial γ s)).trans
    (.mk (γ.subpath s t))) = _
  rw [← Path.Homotopic.Quotient.mk_trans]
  exact congrArg (point (K := K)) h

theorem along_continuous {x : K.S.carrier} (γ : Path K.s₀.as x) :
    Continuous (along γ) := by
  apply continuous_def.mpr
  intro A ha
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  obtain ⟨U,hu,hp,hA⟩ := ha (along γ s) hs
  have ht : γ ⁻¹' U ∈ 𝓝 s := (hu.preimage γ.continuous).mem_nhds hp
  apply mem_of_superset (ordConnectedComponent_mem_nhds.mpr ht)
  intro t h
  have hsub : range (γ.subpath s t) ⊆ U := by
    rw [Path.range_subpath]
    exact image_subset_iff.mpr h
  exact hA ⟨γ t,γ.subpath s t,hsub,along_append γ s t⟩

theorem point_cast {x y : K.S.carrier} (γ : Path K.s₀.as x) (h : y = x) :
    point (K := K) (.mk (γ.cast rfl h)) = point (K := K) (.mk γ) := by
  subst y
  rfl

def origin (K : KahlerBase.{u}) : PathCover K := point (K := K) (.refl K.s₀.as)

theorem along_source {x : K.S.carrier} (γ : Path K.s₀.as x) :
    along γ 0 = origin K := by
  rw [along,initial,Path.subpath_self]
  have he : (Path.refl (γ 0)).cast γ.source.symm rfl =
      (Path.refl K.s₀.as).cast rfl γ.source := by
    ext t
    exact γ.source
  rw [he,point_cast]
  rfl

theorem along_target {x : K.S.carrier} (γ : Path K.s₀.as x) :
    along γ 1 = point (K := K) (.mk γ) := by
  rw [along,initial,Path.subpath_zero_one]
  exact point_cast γ γ.target

theorem origin_joined (p : PathCover K) : Joined (origin K) p := by
  rcases p with ⟨⟨x⟩,δ⟩
  change Path.Homotopic.Quotient K.s₀.as x at δ
  obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
  exact ⟨⟨⟨along γ,along_continuous γ⟩,along_source γ,along_target γ⟩⟩

instance pathConnected : PathConnectedSpace (PathCover K) :=
  ⟨⟨origin K⟩, fun p q ↦ (origin_joined p).symm.trans (origin_joined q)⟩

theorem covering_endpoint (K : KahlerBase.{u}) : IsCoveringMap (endpoint (K := K)) :=
  (quotientCovering K).isCoveringMap _ _

def branch (p : PathCover K) : OpenPartialHomeomorph K.S.carrier (PathCover K) :=
  (covering_endpoint K).isLocalHomeomorph.localInverseAt p

theorem branch_symm (p : PathCover K) : ⇑(branch p).symm = endpoint :=
  IsLocalHomeomorph.localInverseAt_symm _ _

theorem center (p : PathCover K) : branch p (endpoint p) = p :=
  (covering_endpoint K).isLocalHomeomorph.localInverseAt_apply_self

theorem mem_branch (p : PathCover K) : endpoint p ∈ (branch p).source :=
  IsLocalHomeomorph.apply_self_mem_localInverseAt_source _

theorem mem_target (p : PathCover K) : p ∈ (branch p).target :=
  IsLocalHomeomorph.self_mem_localInverseAt_target _

theorem branch_right (p : PathCover K) {x : K.S.carrier} (hx : x ∈ (branch p).source) :
    endpoint (branch p x) = x := by
  rw [← branch_symm p]
  exact (branch p).left_inv hx

theorem branch_left (p : PathCover K) {q : PathCover K} (hq : q ∈ (branch p).target) :
    branch p (endpoint q) = q := by
  rw [← branch_symm p]
  exact (branch p).right_inv hq

def chart (p : PathCover K) : OpenPartialHomeomorph (PathCover K) K.S.model :=
  (branch p).symm.trans (chartAt K.S.model (endpoint p))

theorem chart_apply (p q : PathCover K) :
    chart p q = chartAt K.S.model (endpoint p) (endpoint q) := by
  change chartAt K.S.model (endpoint p) ((branch p).symm q) = _
  rw [branch_symm]

instance charts : ChartedSpace K.S.model (PathCover K) where
  atlas := range chart
  chartAt := chart
  mem_chart_source p := by
    refine ⟨mem_target p,?_⟩
    change (branch p).symm p ∈ (chartAt K.S.model (endpoint p)).source
    rw [branch_symm]
    exact mem_chart_source _ _
  chart_mem_atlas _ := mem_range_self _

theorem chart_change (p q : PathCover K) {z : K.S.model}
    (hz : z ∈ ((chart p).symm.trans (chart q)).source) :
    ((chart p).symm.trans (chart q)) z =
      ((chartAt K.S.model (endpoint p)).symm.trans (chartAt K.S.model (endpoint q))) z := by
  have h : (chartAt K.S.model (endpoint p)).symm z ∈ (branch p).source := hz.1.2
  change chart q (branch p ((chartAt K.S.model (endpoint p)).symm z)) = _
  rw [chart_apply,branch_right p h]
  rfl

instance complex : IsManifold 𝓘(ℂ,K.S.model) ∞ (PathCover K) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  let e := chartAt K.S.model (endpoint p)
  let d := chartAt K.S.model (endpoint q)
  have hs : ((chart p).symm.trans (chart q)).source ⊆ (e.symm.trans d).source := by
    intro z hz
    refine ⟨hz.1.1,?_⟩
    have h : (branch q).symm (branch p (e.symm z)) ∈ d.source := hz.2.2
    rwa [branch_symm,branch_right p hz.1.2] at h
  have hd : ContDiffOn ℂ ∞ (e.symm.trans d) (e.symm.trans d).source := by
    have h := (StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ,K.S.model))
      (chart_mem_atlas K.S.model (endpoint p)) (chart_mem_atlas K.S.model (endpoint q))).1
    change ContDiffOn ℂ ∞ (e.symm.trans d)
      ((e.symm.trans d).source ∩ range (id : K.S.model → K.S.model)) at h
    rwa [range_id,inter_univ] at h
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.comp_id,Function.id_comp,range_id,inter_univ]
  exact (hd.mono hs).congr (fun _ hz ↦ chart_change p q hz)

instance real : IsManifold 𝓘(ℝ,K.S.model) ∞ (PathCover K) :=
  Subfibrations.realAtlasOfComplex _ _

theorem smooth_endpoint :
    ContMDiff 𝓘(ℝ,K.S.model) 𝓘(ℝ,K.S.model) ∞ (endpoint (K := K)) := by
  intro p
  let e := chartAt K.S.model (endpoint p)
  have hp : p ∈ (chart p).source := mem_chart_source K.S.model p
  have he : e (endpoint p) ∈ (chart p).target := by
    change chartAt _ _ _ ∈ _
    rw [← chart_apply p]
    exact (chart p).map_source hp
  have h : (e ∘ endpoint ∘ (chart p).symm) =ᶠ[𝓝 (e (endpoint p))] id := by
    filter_upwards [(chart p).open_target.mem_nhds he] with z hz
    change chartAt K.S.model (endpoint p) (endpoint ((chart p).symm z)) = _
    rw [← chart_apply p]
    exact (chart p).right_inv hz
  have h' : (e ∘ endpoint ∘ (chart p).symm) =ᶠ[𝓝 (chart p p)] id := by
    rw [chart_apply]
    exact h
  exact contMDiffAt_iff.mpr ⟨continuous_endpoint.continuousAt,
    (contDiffAt_id.congr_of_eventuallyEq h').contDiffWithinAt⟩

theorem smooth_branch (p : PathCover K) :
    ContMDiffAt 𝓘(ℝ,K.S.model) 𝓘(ℝ,K.S.model) ∞ (branch p) (endpoint p) := by
  let e := chartAt K.S.model (endpoint p)
  have he : endpoint p ∈ e.source := mem_chart_source _ _
  have h : (chart (branch p (endpoint p)) ∘ branch p ∘ e.symm) =ᶠ[𝓝 (e (endpoint p))] id := by
    rw [center]
    have hu : e.symm ⁻¹' (branch p).source ∈ 𝓝 (e (endpoint p)) :=
      (e.symm.continuousAt (e.map_source he)).preimage_mem_nhds
        ((branch p).open_source.mem_nhds (by rw [e.left_inv he]; exact mem_branch p))
    filter_upwards [hu,e.open_target.mem_nhds (e.map_source he)] with z hz hz'
    change chart p (branch p (e.symm z)) = _
    rw [chart_apply,branch_right p hz]
    exact e.right_inv hz'
  exact contMDiffAt_iff.mpr ⟨(branch p).continuousAt (mem_branch p),
    (contDiffAt_id.congr_of_eventuallyEq h).contDiffWithinAt⟩

def atlas (K : KahlerBase.{u}) :
    CoverAtlas K K.S.model (PathCover K) K.S.carrier where
  label := Equiv.refl _
  base := Equiv.refl _
  branch p := branch p
  center := center
  right p := Filter.eventually_of_mem ((branch p).open_source.mem_nhds (mem_branch p))
    (fun _ h ↦ branch_right p h)
  left p := Filter.eventually_of_mem ((branch p).open_target.mem_nhds (mem_target p))
    (fun _ h ↦ branch_left p h)
  smooth := smooth_endpoint
  local_smooth := smooth_branch

theorem covering (K : KahlerBase.{u}) : IsCoveringMap (atlas K).π := covering_endpoint K

theorem surjective (K : KahlerBase.{u}) : Function.Surjective (atlas K).π := onto K

theorem deck_continuous (K : KahlerBase.{u}) (γ : K.PiOne) :
    Continuous (fun p : PathCover K ↦ (atlas K).label.symm (K.deck γ ((atlas K).label p))) :=
  continuous_deck γ

instance t2 : T2Space (PathCover K) := by
  apply (t2Space_iff _).mpr
  intro p q hpq
  by_cases h : endpoint p = endpoint q
  · exact (covering K).isSeparatedMap p q h hpq
  obtain ⟨U,V,hu,hv,hp,hq,hd⟩ := t2_separation h
  exact ⟨_,_,hu.preimage continuous_endpoint,hv.preimage continuous_endpoint,
    hp,hq,hd.preimage endpoint⟩


theorem point_injective {x : K.S.carrier} :
    Function.Injective (point (K := K) (x := x)) := by
  intro δ η h
  change (Sigma.mk ⟨x⟩ δ : K.Cover) = Sigma.mk ⟨x⟩ η at h
  exact eq_of_heq (Sigma.mk.inj h).2

theorem projected_class {p : PathCover K} (δ : Path (origin K) p) :
    point (K := K) (.mk (δ.map continuous_endpoint)) = p := by
  let γ : Path K.s₀.as (endpoint p) := δ.map continuous_endpoint
  have h : along γ = δ := (covering_endpoint K).eq_of_comp_eq
    (along_continuous γ) δ.continuous rfl 0 ((along_source γ).trans δ.source.symm)
  exact (along_target γ).symm.trans ((congrFun h 1).trans δ.target)

theorem unique_from_origin {p : PathCover K} (δ η : Path.Homotopic.Quotient (origin K) p) :
    δ = η := by
  obtain ⟨δ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
  obtain ⟨η,rfl⟩ := Path.Homotopic.Quotient.mk_surjective η
  apply (covering_endpoint K).injective_path_homotopic_map
  exact point_injective (K := K) ((projected_class δ).trans (projected_class η).symm)

instance simplyConnected : SimplyConnectedSpace (PathCover K) := by
  apply simply_connected_iff_paths_homotopic.mpr
  refine ⟨pathConnected,fun p q ↦ ⟨fun δ η ↦ ?_⟩⟩
  obtain ⟨γ⟩ := origin_joined p
  let c := Path.Homotopic.Quotient.mk γ
  have h := congrArg (fun u ↦ c.symm.trans u) (unique_from_origin (c.trans δ) (c.trans η))
  simpa only [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] using h

end PathCover
end NonlinearBKNMorphism.Graphs.Suspension
