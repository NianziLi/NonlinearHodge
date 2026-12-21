import NonlinearBKNMorphism.Geometry.ParallelTransport.PlaqueContinuation
import Mathlib.Topology.Homotopy.Lifting

/-! # The topology of horizontal plaques -/

noncomputable section
open Set Filter Topology
open scoped Manifold Topology unitInterval

namespace NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas

universe u
variable {X B Z : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  (P : PlaqueAtlas X B Z f)

/-- Continue the plaque through x using the chart with index i. -/
def decode (i x : X.carrier) (b : B.carrier) : X.carrier :=
  (P.chart i).symm (b,(P.chart i x).2)

theorem decode_self {i x : X.carrier} (hx : x ∈ (P.chart i).source) :
    P.decode i x (f x) = x := by
  rw [← P.projects i x hx]
  exact (P.chart i).left_inv hx

theorem decode_target {i x : X.carrier} (hx : x ∈ (P.chart i).source) :
    ∀ᶠ b in 𝓝 (f x), (b,(P.chart i x).2) ∈ (P.chart i).target := by
  have hp : (f x,(P.chart i x).2) ∈ (P.chart i).target := by
    rw [← P.projects i x hx]
    exact (P.chart i).map_source hx
  exact (continuous_id.prodMk continuous_const).continuousAt ((P.chart i).open_target.mem_nhds hp)

theorem decode_proj_of_mem {i x : X.carrier} {b : B.carrier}
    (hb : (b,(P.chart i x).2) ∈ (P.chart i).target) : f (P.decode i x b) = b := by
  unfold decode
  rw [← P.projects i _ ((P.chart i).map_target hb)]
  exact congrArg Prod.fst ((P.chart i).right_inv hb)

/-- Two pointwise charts give the same plaque germ at a common point. -/
def Compatible : Prop :=
  ∀ i j x, x ∈ (P.chart i).source → x ∈ (P.chart j).source →
    P.decode i x =ᶠ[𝓝 (f x)] P.decode j x

/-- A point of the total space, equipped below with the plaque topology. -/
structure PlaquePoint (X : ComplexManifold.{u}) where
  val : X.carrier

/-- The topology in which horizontal plaques are open. -/
def plaqueTopology : TopologicalSpace (PlaquePoint X) where
  IsOpen U := ∀ x ∈ U, ∀ i, x.val ∈ (P.chart i).source →
    ∀ᶠ b in 𝓝 (f x.val), (⟨P.decode i x.val b⟩ : PlaquePoint X) ∈ U
  isOpen_univ := fun _ _ _ _ => Eventually.of_forall fun _ => mem_univ _
  isOpen_inter U V hU hV x hx i hi := (hU x hx.1 i hi).and (hV x hx.2 i hi)
  isOpen_sUnion U hu x hx i hi := by
    obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
    exact (hu V hV x hxV i hi).mono fun b hb => mem_sUnion_of_mem hb hV

theorem ordinary_open_isPlaqueOpen {U : Set X.carrier} (hU : IsOpen U) :
    @IsOpen _ P.plaqueTopology (PlaquePoint.val ⁻¹' U) := by
  intro x hx i hi
  let d := P.decode i x.val
  let e := P.chart i
  have h : (f x.val,(e x.val).2) ∈ e.target := by
    rw [← P.projects i x.val hi]
    exact e.map_source hi
  have hc : ContinuousAt d (f x.val) := by
    have hp : ContinuousAt (fun b : B.carrier => (b,(e x.val).2)) (f x.val) :=
      continuous_id.continuousAt.prodMk continuous_const.continuousAt
    have he : ContinuousAt (e.symm : B.carrier × Z.carrier → X.carrier) (f x.val,(e x.val).2) :=
      e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds h)
    exact ContinuousAt.comp (f := fun b : B.carrier => (b,(e x.val).2)) he hp
  have hmem : d (f x.val) ∈ U := by
    change P.decode i x.val (f x.val) ∈ U
    rw [P.decode_self hi]
    exact hx
  exact hc (hU.mem_nhds hmem)

theorem plaque_isOpen {i x : X.carrier} {U : Set B.carrier}
    (compat : P.Compatible) (hU : IsOpen U)
    (inside : ∀ b ∈ U, (b,(P.chart i x).2) ∈ (P.chart i).target) :
    @IsOpen _ P.plaqueTopology ((fun b => (⟨P.decode i x b⟩ : PlaquePoint X)) '' U) := by
  rintro y ⟨b,hb,rfl⟩ j hj
  let z := P.decode i x b
  have ht := inside b hb
  have heq := congrArg Prod.snd ((P.chart i).right_inv ht)
  have he : (P.chart i z).2 = (P.chart i x).2 := heq
  have hf : f z = b := P.decode_proj_of_mem ht
  change ∀ᶠ q in 𝓝 (f z), (⟨P.decode j z q⟩ : PlaquePoint X) ∈ _
  have common := compat j i z hj ((P.chart i).map_target ht)
  filter_upwards [common, hf.symm ▸ hU.mem_nhds hb] with q eq hq
  exact ⟨q,hq,congrArg PlaquePoint.mk (by simpa only [decode,he] using eq.symm)⟩

/-- With its horizontal topology the projection is a local homeomorphism. -/
theorem plaque_localHomeomorph (compat : P.Compatible) :
    @IsLocalHomeomorph (PlaquePoint X) B.carrier P.plaqueTopology B.topology (f ∘ PlaquePoint.val) := by
  letI : TopologicalSpace (PlaquePoint X) := P.plaqueTopology
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    refine (continuous_fst.continuousAt.comp ((P.chart z).continuousAt (P.center z))).congr ?_
    filter_upwards [(P.chart z).open_source.mem_nhds (P.center z)] with t ht
    exact P.projects z t ht
  have hv : Continuous (PlaquePoint.val : PlaquePoint X → X.carrier) :=
    continuous_def.mpr fun U hU => P.ordinary_open_isPlaqueOpen hU
  apply IsLocalHomeomorph.mk
  intro x
  let i := x.val
  let e := P.chart i
  let U : Set B.carrier := (fun b : B.carrier => (b,(e x.val).2)) ⁻¹' e.target
  let d : B.carrier → PlaquePoint X := fun b => ⟨P.decode i x.val b⟩
  have hU : IsOpen U := e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hx : f x.val ∈ U := mem_of_mem_nhds (P.decode_target (i := i) (P.center x.val))
  have eq (b) (hb : b ∈ U) : f (d b).val = b := P.decode_proj_of_mem (i := i) (x := x.val) hb
  have dh : ContinuousOn d U := by
    intro b hb
    let y := d b
    have ht : (b,(e x.val).2) ∈ e.target := hb
    have hy : y.val ∈ e.source := e.map_target ht
    have heq := congrArg Prod.snd (e.right_inv ht)
    have he : (e y.val).2 = (e x.val).2 := heq
    rw [ContinuousWithinAt, tendsto_def]
    intro W hW
    obtain ⟨O, hOW, oO, hyO⟩ := mem_nhds_iff.mp hW
    have hIn := oO y hyO i hy
    change ∀ᶠ c in 𝓝 (f y.val), (⟨e.symm (c,(e y.val).2)⟩ : PlaquePoint X) ∈ O at hIn
    rw [eq b hb, he] at hIn
    exact mem_nhdsWithin_of_mem_nhds (hIn.mono fun c hc => hOW hc)
  refine ⟨{
    toFun := f ∘ PlaquePoint.val
    invFun := d
    source := d '' U
    target := U
    open_source := P.plaque_isOpen (i := i) (x := x.val) compat hU (fun _ h => h)
    open_target := hU
    map_source' := ?_
    map_target' := fun b hb => mem_image_of_mem d hb
    left_inv' := ?_
    right_inv' := eq
    continuousOn_toFun := (hf.comp hv).continuousOn
    continuousOn_invFun := dh }, ?_, fun _ _ => rfl⟩
  · rintro y ⟨b,hb,rfl⟩
    change f (d b).val ∈ U
    rwa [eq b hb]
  · rintro y ⟨b,hb,rfl⟩
    change d (f (d b).val) = d b
    rw [eq b hb]
  · exact ⟨f x.val,hx,by cases x; exact congrArg PlaquePoint.mk (P.decode_self (P.center _))⟩

end NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas
