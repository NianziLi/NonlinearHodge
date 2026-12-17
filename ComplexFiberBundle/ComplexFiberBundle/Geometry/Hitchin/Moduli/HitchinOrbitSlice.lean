import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinSlice

/-! # From a local gauge product to a chart on the orbit quotient -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.HitchinSlice

section ProperAction

variable {G X U : Type*}
  [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace U]
  [MulAction G X] [ProperSMul G X]

/-- Every open neighborhood of the stabilizer contains all
transporters between sufficiently nearby points. -/
theorem exists_transporter_neighborhood_of_stabilizer (x : X)
    {W : Set G} (openW : IsOpen W) (contains : ∀ g : G, g • x = x → g ∈ W) :
    ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N, ∀ z ∈ N, ∀ g : G, g • y = z → g ∈ W := by
  let anchor : G × X → X × X := fun p => (p.1 • p.2,p.2)
  let bad := anchor '' (Wᶜ ×ˢ (univ : Set X))
  have closed : IsClosed bad :=
    (ProperSMul.isProperMap_smul_pair (G := G) (X := X)).isClosedMap _
      (openW.isClosed_compl.prod isClosed_univ)
  have good : (x,x) ∈ badᶜ := by
    rintro ⟨⟨g,y⟩,hy,eq⟩
    have ey : y = x := congrArg Prod.snd eq
    have hg : g • x = x := by
      have e : g • y = x := congrArg Prod.fst eq
      simpa only [ey] using e
    exact hy.1 (contains g hg)
  obtain ⟨A,B,hA,hxA,hB,hxB,hab⟩ :=
    mem_nhds_prod_iff'.1 (closed.isOpen_compl.mem_nhds good)
  refine ⟨A ∩ B, hA.inter hB, ⟨hxA,hxB⟩, ?_⟩
  intro y hy z hz g e
  by_contra h
  have pair : (z,y) ∈ badᶜ := hab ⟨hz.1,hy.2⟩
  exact pair ⟨(g,y),⟨h,mem_univ _⟩,Prod.ext e rfl⟩

/-- Near a point with trivial stabilizer, all transporters between
nearby points lie in any specified neighborhood of the identity. -/
theorem exists_transporter_neighborhood (x : X)
    (freeAt : ∀ g : G, g • x = x → g = 1)
    {W : Set G} (openW : IsOpen W) (oneW : 1 ∈ W) :
    ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N, ∀ z ∈ N, ∀ g : G, g • y = z → g ∈ W :=
  exists_transporter_neighborhood_of_stabilizer x openW fun g hg => freeAt g hg ▸ oneW

/-- The natural map from a space to its orbit quotient. -/
def orbitMk (x : X) : MulAction.orbitRel.Quotient G X := Quotient.mk'' x

omit [TopologicalSpace G] [TopologicalSpace X] [ProperSMul G X] in
theorem orbitMk_eq_of_smul {y z : X} {g : G} (h : g • y = z) :
    orbitMk (G := G) z = orbitMk y :=
  Quotient.sound' (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g,h⟩))

omit [TopologicalSpace G] [ProperSMul G X] in
theorem isOpenMap_orbitMk [ContinuousConstSMul G X] : IsOpenMap (orbitMk (G := G) (X := X)) :=
  isOpenMap_quotient_mk'_mul

omit [TopologicalSpace G] [ProperSMul G X] in
theorem continuous_orbitMk : Continuous (orbitMk (G := G) (X := X)) :=
  continuous_quot_mk

omit [ProperSMul G X] in
/-- Transporters between sufficiently nearby points lie in any
specified neighborhood of the identity. -/
def TransportersNearIdentity (x : X) : Prop :=
  ∀ W : Set G, IsOpen W → 1 ∈ W →
    ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N, ∀ z ∈ N, ∀ g : G, g • y = z → g ∈ W

omit [ProperSMul G X] in
/-- Each orbit equivalence between sufficiently nearby points is
represented by an element in any given identity neighborhood. -/
def OrbitTransportersNearIdentity (x : X) : Prop :=
  ∀ W : Set G, IsOpen W → 1 ∈ W →
    ∃ N : Set X, IsOpen N ∧ x ∈ N ∧
      ∀ y ∈ N, ∀ z ∈ N, (∃ a : G, a • y = z) → ∃ a ∈ W, a • y = z

omit [ProperSMul G X] in
theorem TransportersNearIdentity.nearby_orbits {x : X} (h : TransportersNearIdentity (G := G) x) :
    OrbitTransportersNearIdentity (G := G) x := by
  intro W hW h1
  obtain ⟨N,hN,hx,near⟩ := h W hW h1
  refine ⟨N,hN,hx,fun y hy z hz ⟨a,ha⟩ => ⟨a,near y hy z hz a ha,ha⟩⟩

omit [ProperSMul G X] in
/-- If the stabilizer acts trivially, a transporter sufficiently
close to it can be replaced by one close to the identity. -/
theorem orbitTransportersNearIdentity_of_trivial_stabilizer_action [ContinuousMul G] (x : X)
    (control : ∀ V : Set G, IsOpen V → (∀ a : G, a • x = x → a ∈ V) →
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N, ∀ z ∈ N, ∀ a : G, a • y = z → a ∈ V)
    (trivial : ∀ a : G, a • x = x → ∀ y : X, a • y = y) :
    OrbitTransportersNearIdentity (G := G) x := by
  intro W hW oneW
  let K := MulAction.stabilizer G x
  let V : Set G := ⋃ b : K, (fun a : G => a * (b : G)⁻¹) ⁻¹' W
  have openV : IsOpen V := isOpen_iUnion fun _ => hW.preimage (continuous_id.mul continuous_const)
  have includes (a : G) (ha : a • x = x) : a ∈ V := by
    refine mem_iUnion.mpr ⟨⟨a,ha⟩,?_⟩
    change a * a⁻¹ ∈ W
    rwa [mul_inv_cancel]
  obtain ⟨N,openN,hx,hn⟩ := control V openV includes
  refine ⟨N,openN,hx,?_⟩
  rintro y hy z hz ⟨a,ha⟩
  obtain ⟨b,hb⟩ := mem_iUnion.mp (hn y hy z hz a ha)
  have fixed : (b : G)⁻¹ • x = x := K.inv_mem b.property
  exact ⟨a * (b : G)⁻¹,hb,by rw [mul_smul,trivial _ fixed y,ha]⟩

omit [ProperSMul G X] in
/-- A local product gives a chart whenever transporters between points
near the base point stay in the identity germ. -/
theorem exists_orbit_chart_of_transporters [ContinuousSMul G X] (x : X) (u₀ : U)
    (transporters : OrbitTransportersNearIdentity (G := G) x)
    {window : Set U} (openWindow : IsOpen window) (inWindow : u₀ ∈ window)
    (slice : U → X) (coordinates : X → G × U) (slice_at : slice u₀ = x)
    (slice_cont : ∀ᶠ u in 𝓝 u₀, ContinuousAt slice u)
    (coordinates_cont : ∀ᶠ z in 𝓝 x, ContinuousAt coordinates z)
    (left : ∀ᶠ z in 𝓝 x, (coordinates z).1 • slice (coordinates z).2 = z)
    (right : ∀ᶠ p : G × U in 𝓝 ((1 : G),u₀), coordinates (p.1 • slice p.2) = p) :
    ∃ S : Set U, ∃ Q : Set (MulAction.orbitRel.Quotient G X),
      IsOpen S ∧ u₀ ∈ S ∧ S ⊆ window ∧ IsOpen Q ∧ orbitMk (G := G) x ∈ Q ∧
      ∃ e : S ≃ₜ Q,
        (∀ u : S, (e u : MulAction.orbitRel.Quotient G X) = orbitMk (slice u)) ∧
        ∀ᶠ z in 𝓝 x, ∃ hz : orbitMk (G := G) z ∈ Q,
          (e.symm ⟨orbitMk z,hz⟩ : U) = (coordinates z).2 := by
  have leftCont : ∀ᶠ z in 𝓝 x, ContinuousAt coordinates z ∧
      (coordinates z).1 • slice (coordinates z).2 = z :=
    coordinates_cont.and left
  obtain ⟨A,hAA,hA,hxA⟩ := eventually_nhds_iff.1 leftCont
  have contA : ContinuousOn coordinates A := fun z hz => (hAA z hz).1.continuousWithinAt
  let act : G × U → X := fun p => p.1 • slice p.2
  have act_base : act (1,u₀) = x := by simp [act,slice_at]
  have act_cont : ContinuousAt act (1,u₀) := continuousAt_fst.smul
    (slice_cont.self_of_nhds.comp (f := Prod.snd) continuousAt_snd)
  have actA : ∀ᶠ p : G × U in 𝓝 ((1 : G),u₀), act p ∈ A := by
    have h := hA.mem_nhds hxA
    rw [← act_base] at h
    exact act_cont.eventually h
  have good : {p : G × U | coordinates (act p) = p ∧ act p ∈ A} ∈ 𝓝 ((1 : G),u₀) :=
    right.and actA
  obtain ⟨W,V,hW,h1,hV,huV,hprod⟩ := mem_nhds_prod_iff'.1 good
  obtain ⟨N,hN,hxN,transporter⟩ := transporters W hW h1
  have near : ∀ᶠ u in 𝓝 u₀, u ∈ V ∧ u ∈ window ∧ slice u ∈ N ∧ ContinuousAt slice u := by
    have nearV : ∀ᶠ u in 𝓝 u₀, u ∈ V := hV.mem_nhds huV
    have nearWindow : ∀ᶠ u in 𝓝 u₀, u ∈ window := openWindow.mem_nhds inWindow
    refine nearV.and (nearWindow.and ?_)
    have h := hN.mem_nhds hxN
    rw [← slice_at] at h
    exact (slice_cont.self_of_nhds.eventually h).and slice_cont
  obtain ⟨S,hSsub,hS,huS⟩ := eventually_nhds_iff.1 near
  have HS : S ⊆ V := fun u hu => (hSsub u hu).1
  have sN : MapsTo slice S N := fun u hu => (hSsub u hu).2.2.1
  have sCont : ContinuousOn slice S := fun u hu => (hSsub u hu).2.2.2.continuousWithinAt
  have onRect {g : G} {u : U} (hg : g ∈ W) (hu : u ∈ S) :
      coordinates (g • slice u) = (g,u) ∧ g • slice u ∈ A :=
    hprod (show (g,u) ∈ W ×ˢ V from ⟨hg,HS hu⟩)
  have injOrbit {u v : U} (hu : u ∈ S) (hv : v ∈ S)
      (eq : orbitMk (G := G) (slice u) = orbitMk (slice v)) : u = v := by
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact' eq))
    obtain ⟨a,aw,ha⟩ := transporter (slice v) (sN hv) (slice u) (sN hu) ⟨g,hg⟩
    have h₁ := congrArg Prod.snd (onRect aw hv).1
    have h₂ := congrArg Prod.snd (onRect h1 hu).1
    rw [ha] at h₁
    rw [one_smul] at h₂
    exact h₂.symm.trans h₁
  let Q := (orbitMk (G := G) (X := X) ∘ slice) '' S
  let localDomain (B : Set U) := A ∩ coordinates ⁻¹' (W ×ˢ B)
  have openDomain {B : Set U} (hB : IsOpen B) : IsOpen (localDomain B) :=
    contA.isOpen_inter_preimage hA (hW.prod hB)
  have image_eq {B : Set U} (hB : B ⊆ S) :
      orbitMk (G := G) '' localDomain B = (orbitMk (G := G) ∘ slice) '' B := by
    ext b
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨(coordinates y).2, hy.2.2, ?_⟩
      exact (orbitMk_eq_of_smul (hAA y hy.1).2).symm
    · rintro ⟨u,hu,rfl⟩
      have p := onRect h1 (hB hu)
      refine ⟨slice u, ⟨?_,?_⟩, rfl⟩
      · simpa only [one_smul] using p.2
      · change coordinates (slice u) ∈ W ×ˢ B
        have c : coordinates (slice u) = (1,u) := by simpa only [one_smul] using p.1
        rw [c]
        exact ⟨h1,hu⟩
  have openQ : IsOpen Q := by
    rw [show Q = orbitMk (G := G) '' localDomain S from (image_eq Subset.rfl).symm]
    exact isOpenMap_orbitMk _ (openDomain hS)
  let f : S → Q := fun u => ⟨orbitMk (slice u),⟨u,u.property,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v eq
      apply Subtype.ext
      exact injOrbit u.property v.property (congrArg Subtype.val eq)
    · rintro ⟨b,⟨u,hu,rfl⟩⟩
      exact ⟨⟨u,hu⟩,rfl⟩
  have fc : Continuous f :=
    ((continuous_orbitMk.comp_continuousOn sCont).restrict).subtype_mk _
  have fo : IsOpenMap f := by
    intro B hB
    let B' := (Subtype.val : S → U) '' B
    have openB' : IsOpen B' := hS.isOpenMap_subtype_val B hB
    have subB : B' ⊆ S := fun _ ⟨u,_,eq⟩ => eq ▸ u.property
    have hOp : IsOpen ((orbitMk (G := G) ∘ slice) '' B') := by
      rw [← image_eq subB]
      exact isOpenMap_orbitMk _ (openDomain openB')
    have eq : f '' B = (Subtype.val : Q → MulAction.orbitRel.Quotient G X) ⁻¹'
        ((orbitMk (G := G) ∘ slice) '' B') := by
      ext b
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u,⟨u,hu,rfl⟩,rfl⟩
      · rintro ⟨_,⟨u,hu,rfl⟩,eq⟩
        exact ⟨u,hu,Subtype.ext eq⟩
    rw [eq]
    exact hOp.preimage continuous_subtype_val
  let e := Equiv.ofBijective f hf
  let h : S ≃ₜ Q := ⟨e,fc,e.continuous_symm_iff.2 fo⟩
  refine ⟨S,Q,hS,huS,fun u hu => (hSsub u hu).2.1,openQ,⟨u₀,huS,?_⟩,
    h,fun _ => rfl,?_⟩
  · change orbitMk (G := G) (slice u₀) = orbitMk x
    rw [slice_at]
  · have cx : coordinates x = (1,u₀) := by
      simpa only [one_smul,slice_at] using (onRect h1 huS).1
    have hx : x ∈ localDomain S := by
      refine ⟨hxA,?_⟩
      change coordinates x ∈ W ×ˢ S
      rw [cx]
      exact ⟨h1,huS⟩
    have nearP : ∀ᶠ z in 𝓝 x, z ∈ localDomain S := (openDomain hS).mem_nhds hx
    filter_upwards [nearP] with z hz
    let u : S := ⟨(coordinates z).2,hz.2.2⟩
    have point : orbitMk (G := G) z = (h u : MulAction.orbitRel.Quotient G X) :=
      orbitMk_eq_of_smul (hAA z hz.1).2
    have hq : orbitMk (G := G) z ∈ Q := point ▸ (h u).property
    have eq : (⟨orbitMk (G := G) z,hq⟩ : Q) = h u := Subtype.ext point
    refine ⟨hq,?_⟩
    rw [eq,h.symm_apply_apply]

/-- A local product for a proper action at a free point induces a
homeomorphism from an open slice onto an open set in the orbit quotient. -/
theorem exists_orbit_chart (x : X) (u₀ : U)
    (freeAt : ∀ g : G, g • x = x → g = 1)
    {window : Set U} (openWindow : IsOpen window) (inWindow : u₀ ∈ window)
    (slice : U → X) (coordinates : X → G × U) (slice_at : slice u₀ = x)
    (slice_cont : ∀ᶠ u in 𝓝 u₀, ContinuousAt slice u)
    (coordinates_cont : ∀ᶠ z in 𝓝 x, ContinuousAt coordinates z)
    (left : ∀ᶠ z in 𝓝 x, (coordinates z).1 • slice (coordinates z).2 = z)
    (right : ∀ᶠ p : G × U in 𝓝 ((1 : G),u₀), coordinates (p.1 • slice p.2) = p) :
    ∃ S : Set U, ∃ Q : Set (MulAction.orbitRel.Quotient G X),
      IsOpen S ∧ u₀ ∈ S ∧ S ⊆ window ∧ IsOpen Q ∧ orbitMk (G := G) x ∈ Q ∧
      ∃ e : S ≃ₜ Q,
        (∀ u : S, (e u : MulAction.orbitRel.Quotient G X) = orbitMk (slice u)) ∧
        ∀ᶠ z in 𝓝 x, ∃ hz : orbitMk (G := G) z ∈ Q,
          (e.symm ⟨orbitMk z,hz⟩ : U) = (coordinates z).2 := by
  exact exists_orbit_chart_of_transporters x u₀
    (TransportersNearIdentity.nearby_orbits (fun _ => exists_transporter_neighborhood x freeAt)) openWindow inWindow slice coordinates
    slice_at slice_cont coordinates_cont left right

end ProperAction

section TopologicalSolutionOrbitChart

variable {G U E Q : Type*}
  [TopologicalSpace G] [Zero G] [TopologicalSpace U] [Zero U]
  [TopologicalSpace E] [Group Q] [TopologicalSpace Q]
  {solution : E → Prop} [MulAction Q (Subtype solution)] [ProperSMul Q (Subtype solution)]

/-- The topological data of a local solution product, also used when the
ambient space is a manifold with local coordinates. -/
structure SolutionProductGerm (act : G × E → E) (solution : E → Prop) (x : E) where
  coordinates : E → G × U
  sectionMap : U → E
  coordinates_at : coordinates x = (0,0)
  section_at : sectionMap 0 = x
  coordinates_continuous : ∀ᶠ z in 𝓝 x, ContinuousAt coordinates z
  section_continuous : ∀ᶠ u in 𝓝 (0 : U), ContinuousAt sectionMap u
  covers : ∀ᶠ z in 𝓝 x, solution z → act ((coordinates z).1,sectionMap (coordinates z).2) = z
  parametrizes : ∀ᶠ p in 𝓝 ((0,0) : G × U),
    solution (act (p.1,sectionMap p.2)) ∧ coordinates (act (p.1,sectionMap p.2)) = p

omit [ProperSMul Q (Subtype solution)] in
/-- Translate the vector-valued gauge coordinates of the implicit
solution product into coordinates valued in the actual group. -/
theorem SolutionProductGerm.exists_group_coordinate_germ
    {act : G × E → E} {x : E} (P : SolutionProductGerm act solution x) (hx : solution x)
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0)
    (identity : ∀ z, act (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      ((groupChart.symm a • z : Subtype solution) : E) = act (a,(z : E)))
    :
    ∃ W : Set U, ∃ slice : U → Subtype solution,
      ∃ coordinates : Subtype solution → Q × U,
      IsOpen W ∧ (0 : U) ∈ W ∧
      (∀ u ∈ W, solution (P.sectionMap u)) ∧
      (∀ u ∈ W, (slice u : E) = P.sectionMap u) ∧
      slice 0 = ⟨x,hx⟩ ∧
      (∀ z, (coordinates z).2 = (P.coordinates (z : E)).2) ∧
      (∀ᶠ u in 𝓝 (0 : U), ContinuousAt slice u) ∧
      (∀ᶠ z in 𝓝 (⟨x,hx⟩ : Subtype solution), ContinuousAt coordinates z) ∧
      (∀ᶠ z in 𝓝 (⟨x,hx⟩ : Subtype solution), (coordinates z).1 • slice (coordinates z).2 = z) ∧
      ∀ᶠ p : Q × U in 𝓝 ((1 : Q),(0 : U)), coordinates (p.1 • slice p.2) = p := by
  classical
  let x' : Subtype solution := ⟨x,hx⟩
  have image_zero : (0 : G) ∈ groupChart.target := chart_one ▸ groupChart.map_source one_mem
  have zeroPair : Tendsto (fun u : U => ((0 : G),u)) (𝓝 0) (𝓝 ((0,0) : G × U)) :=
    continuousAt_const.prodMk continuousAt_id
  have solved : ∀ᶠ u in 𝓝 (0 : U), solution (P.sectionMap u) :=
    (zeroPair.eventually P.parametrizes).mono fun u hu => by simpa only [identity] using hu.1
  obtain ⟨window,hwin,openWindow,zeroWindow⟩ := eventually_nhds_iff.1 solved
  let slice : U → Subtype solution := fun u =>
    if h : solution (P.sectionMap u) then ⟨P.sectionMap u,h⟩ else x'
  have slice_value {u : U} (h : solution (P.sectionMap u)) : (slice u : E) = P.sectionMap u := by
    simp [slice,h]
  have slice_at : slice 0 = x' := Subtype.ext ((slice_value (hwin 0 zeroWindow)).trans P.section_at)
  have slice_cont : ∀ᶠ u in 𝓝 (0 : U), ContinuousAt slice u := by
    have inWindow : ∀ᶠ u in 𝓝 (0 : U), u ∈ window := openWindow.mem_nhds zeroWindow
    filter_upwards [inWindow, P.section_continuous] with u hu hd
    unfold ContinuousAt
    apply tendsto_subtype_rng.2
    have nearWindow : ∀ᶠ v in 𝓝 u, v ∈ window := openWindow.mem_nhds hu
    exact hd.congr_of_eventuallyEq
      (nearWindow.mono fun v hv => slice_value (hwin v hv))
  let coordinates : Subtype solution → Q × U := fun z =>
    (groupChart.symm (P.coordinates (z : E)).1,(P.coordinates (z : E)).2)
  have nearVal : Tendsto (Subtype.val : Subtype solution → E) (𝓝 x') (𝓝 x) :=
    continuousAt_subtype_val
  have nearCoords : Tendsto P.coordinates (𝓝 x) (𝓝 0) := by
    simpa only [ContinuousAt, P.coordinates_at, Prod.zero_eq_mk] using P.coordinates_continuous.self_of_nhds
  have gauge_near : ∀ᶠ z : Subtype solution in 𝓝 x',
      (P.coordinates (z : E)).1 ∈ groupChart.target := by
    have near : Tendsto (fun z : Subtype solution => (P.coordinates (z : E)).1) (𝓝 x') (𝓝 0) :=
      (continuousAt_fst.tendsto.comp nearCoords).comp nearVal
    exact near.eventually (groupChart.open_target.mem_nhds image_zero)
  have coordinates_cont : ∀ᶠ z in 𝓝 x', ContinuousAt coordinates z := by
    filter_upwards [nearVal.eventually (P.coordinates_continuous),gauge_near]
      with z hz hg
    have h := hz.comp (f := (Subtype.val : Subtype solution → E)) continuousAt_subtype_val
    have first := (groupChart.continuousAt_symm hg).comp
      (f := fun p : Subtype solution => (P.coordinates (p : E)).1) h.fst
    exact first.prodMk h.snd
  have nearSlice : Tendsto (fun z : Subtype solution => (P.coordinates (z : E)).2) (𝓝 x') (𝓝 0) :=
    (continuousAt_snd.tendsto.comp nearCoords).comp nearVal
  have left : ∀ᶠ z in 𝓝 x', (coordinates z).1 • slice (coordinates z).2 = z := by
    filter_upwards [nearVal.eventually P.covers, gauge_near, nearSlice.eventually solved]
      with z hz hg hs
    apply Subtype.ext
    change ((groupChart.symm (P.coordinates (z : E)).1 •
      slice (P.coordinates (z : E)).2 : Subtype solution) : E) = (z : E)
    rw [compatible _ hg, slice_value hs]
    exact hz z.property
  let incoming : Q × U → G × U := fun p => (groupChart p.1,p.2)
  have incoming_near : Tendsto incoming (𝓝 ((1 : Q),(0 : U))) (𝓝 ((0,0) : G × U)) := by
    have hfst : ContinuousAt (Prod.fst : Q × U → Q) ((1 : Q),(0 : U)) := continuousAt_fst
    have hsnd : ContinuousAt (Prod.snd : Q × U → U) ((1 : Q),(0 : U)) := continuousAt_snd
    have ht := ((groupChart.continuousAt one_mem).comp (f := Prod.fst) hfst).prodMk hsnd
    simpa only [ContinuousAt, Function.comp_apply, chart_one] using ht
  have source_near : ∀ᶠ p : Q × U in 𝓝 ((1 : Q),(0 : U)), p.1 ∈ groupChart.source :=
    continuousAt_fst.eventually (groupChart.open_source.mem_nhds one_mem)
  have right : ∀ᶠ p : Q × U in 𝓝 ((1 : Q),(0 : U)), coordinates (p.1 • slice p.2) = p := by
    filter_upwards [incoming_near.eventually P.parametrizes, source_near,
      continuousAt_snd.eventually solved] with p eq hp hs
    have xEq : ((p.1 • slice p.2 : Subtype solution) : E) = act (groupChart p.1,P.sectionMap p.2) := by
      have h := compatible (groupChart p.1) (groupChart.map_source hp) (slice p.2)
      simpa only [groupChart.left_inv hp, slice_value hs] using h
    change (groupChart.symm (P.coordinates ((p.1 • slice p.2 : Subtype solution) : E)).1,
      (P.coordinates ((p.1 • slice p.2 : Subtype solution) : E)).2) = p
    rw [xEq, show P.coordinates (act (groupChart p.1,P.sectionMap p.2)) = (groupChart p.1,p.2) from eq.2]
    exact Prod.ext (groupChart.left_inv hp) rfl
  exact ⟨window,slice,coordinates,openWindow,zeroWindow,hwin,
    (fun u hu => slice_value (hwin u hu)),slice_at,(fun _ => rfl),slice_cont,
    coordinates_cont,left,right⟩

omit [ProperSMul Q (Subtype solution)] in
/-- Apply the orbit-chart construction to the solution product computed
from the implicit graph. The gauge chart identifies the vector
parameter zero with the identity of the actual group. -/
theorem SolutionProductGerm.exists_regular_orbit_chart_of_transporters
    [ContinuousSMul Q (Subtype solution)]
    {act : G × E → E} {x : E} (P : SolutionProductGerm act solution x) (hx : solution x)
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0)
    (identity : ∀ z, act (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      ((groupChart.symm a • z : Subtype solution) : E) = act (a,(z : E)))
    (transporters : OrbitTransportersNearIdentity (G := Q) (⟨x,hx⟩ : Subtype solution)) :
    ∃ S : Set U, ∃ A : Set (MulAction.orbitRel.Quotient Q (Subtype solution)),
      IsOpen S ∧ 0 ∈ S ∧ IsOpen A ∧ orbitMk (G := Q) (⟨x,hx⟩ : Subtype solution) ∈ A ∧
      ∃ solved : ∀ u ∈ S, solution (P.sectionMap u),
      ∃ e : S ≃ₜ A,
        (∀ u : S, (e u : MulAction.orbitRel.Quotient Q (Subtype solution)) =
          orbitMk (G := Q) (⟨P.sectionMap u,solved u u.property⟩ : Subtype solution)) ∧
        ∀ᶠ z : Subtype solution in 𝓝 ⟨x,hx⟩, ∃ hz : orbitMk (G := Q) z ∈ A,
          (e.symm ⟨orbitMk z,hz⟩ : U) = (P.coordinates (z : E)).2 := by
  obtain ⟨window,slice,coordinates,hW,h0,solved,value,slice_at,labels_eq,
    slice_cont,coordinates_cont,left,right⟩ :=
    P.exists_group_coordinate_germ hx groupChart one_mem chart_one identity compatible
  obtain ⟨S,A,hS,h0S,sub,hA,hxA,e,he,labels⟩ :=
    exists_orbit_chart_of_transporters (⟨x,hx⟩ : Subtype solution) 0 transporters hW h0 slice coordinates slice_at
      slice_cont coordinates_cont left right
  refine ⟨S,A,hS,h0S,hA,hxA,fun u hu => solved u (sub hu),e,?_,?_⟩
  · intro u
    rw [he]
    apply congrArg (orbitMk (G := Q))
    exact Subtype.ext (value u (sub u.property))
  · filter_upwards [labels] with z hz
    obtain ⟨hq,h⟩ := hz
    exact ⟨hq,h.trans (labels_eq z)⟩

theorem SolutionProductGerm.exists_regular_orbit_chart
    {act : G × E → E} {x : E} (P : SolutionProductGerm act solution x) (hx : solution x)
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0)
    (identity : ∀ z, act (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      ((groupChart.symm a • z : Subtype solution) : E) = act (a,(z : E)))
    (freeAt : ∀ g : Q, g • (⟨x,hx⟩ : Subtype solution) = ⟨x,hx⟩ → g = 1) :
    ∃ S : Set U, ∃ A : Set (MulAction.orbitRel.Quotient Q (Subtype solution)),
      IsOpen S ∧ 0 ∈ S ∧ IsOpen A ∧ orbitMk (G := Q) (⟨x,hx⟩ : Subtype solution) ∈ A ∧
      ∃ solved : ∀ u ∈ S, solution (P.sectionMap u),
      ∃ e : S ≃ₜ A,
        (∀ u : S, (e u : MulAction.orbitRel.Quotient Q (Subtype solution)) =
          orbitMk (G := Q) (⟨P.sectionMap u,solved u u.property⟩ : Subtype solution)) ∧
        ∀ᶠ z : Subtype solution in 𝓝 ⟨x,hx⟩, ∃ hz : orbitMk (G := Q) z ∈ A,
          (e.symm ⟨orbitMk z,hz⟩ : U) = (P.coordinates (z : E)).2 := by
  exact P.exists_regular_orbit_chart_of_transporters hx groupChart one_mem chart_one
    identity compatible (TransportersNearIdentity.nearby_orbits (fun _ =>
      exists_transporter_neighborhood (G := Q) (⟨x,hx⟩ : Subtype solution) freeAt))

end TopologicalSolutionOrbitChart

section SolutionOrbitChart

variable {𝕜 : Type*} [RCLike 𝕜]
variable {G U E Q : Type*}
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Group Q] [TopologicalSpace Q]
  {solution : E → Prop} [MulAction Q (Subtype solution)] [ProperSMul Q (Subtype solution)]

/-- Retain the topological germ of a complex or real solution product. -/
def SolutionProduct.toTopologicalGerm
    {act : G × E → E} {x : E} {tangent : U →L[𝕜] E} {n : WithTop ℕ∞}
    (P : SolutionProduct n act solution x tangent) (hn : n ≠ ∞) :
    SolutionProductGerm (U := U) act solution x where
  coordinates := P.coordinates
  sectionMap := P.sectionMap
  coordinates_at := P.coordinates_at
  section_at := P.section_at
  coordinates_continuous := (P.coordinates_smooth.eventually hn).mono fun _ hz => hz.continuousAt
  section_continuous := (P.section_smooth.eventually hn).mono fun _ hz => hz.continuousAt
  covers := P.covers
  parametrizes := P.parametrizes

omit [ProperSMul Q (Subtype solution)] in
/-- Translate the vector-valued gauge coordinates of the implicit
solution product into coordinates valued in the actual group. -/
theorem SolutionProduct.exists_group_coordinate_germ
    {act : G × E → E} {x : E} {tangent : U →L[𝕜] E}
    (P : SolutionProduct 2 act solution x tangent) (hx : solution x)
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0)
    (identity : ∀ z, act (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      ((groupChart.symm a • z : Subtype solution) : E) = act (a,(z : E)))
    :
    ∃ W : Set U, ∃ slice : U → Subtype solution,
      ∃ coordinates : Subtype solution → Q × U,
      IsOpen W ∧ (0 : U) ∈ W ∧
      (∀ u ∈ W, solution (P.sectionMap u)) ∧
      (∀ u ∈ W, (slice u : E) = P.sectionMap u) ∧
      slice 0 = ⟨x,hx⟩ ∧
      (∀ z, (coordinates z).2 = (P.coordinates (z : E)).2) ∧
      (∀ᶠ u in 𝓝 (0 : U), ContinuousAt slice u) ∧
      (∀ᶠ z in 𝓝 (⟨x,hx⟩ : Subtype solution), ContinuousAt coordinates z) ∧
      (∀ᶠ z in 𝓝 (⟨x,hx⟩ : Subtype solution), (coordinates z).1 • slice (coordinates z).2 = z) ∧
      ∀ᶠ p : Q × U in 𝓝 ((1 : Q),(0 : U)), coordinates (p.1 • slice p.2) = p :=
  (P.toTopologicalGerm (by norm_num)).exists_group_coordinate_germ
    hx groupChart one_mem chart_one identity compatible

/-- Apply the orbit-chart construction to the solution product computed
from the implicit graph. The gauge chart identifies the vector
parameter zero with the identity of the actual group. -/
theorem SolutionProduct.exists_regular_orbit_chart
    {act : G × E → E} {x : E} {tangent : U →L[𝕜] E}
    (P : SolutionProduct 2 act solution x tangent) (hx : solution x)
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0)
    (identity : ∀ z, act (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      ((groupChart.symm a • z : Subtype solution) : E) = act (a,(z : E)))
    (freeAt : ∀ g : Q, g • (⟨x,hx⟩ : Subtype solution) = ⟨x,hx⟩ → g = 1) :
    ∃ S : Set U, ∃ A : Set (MulAction.orbitRel.Quotient Q (Subtype solution)),
      IsOpen S ∧ 0 ∈ S ∧ IsOpen A ∧ orbitMk (G := Q) (⟨x,hx⟩ : Subtype solution) ∈ A ∧
      ∃ solved : ∀ u ∈ S, solution (P.sectionMap u),
      ∃ e : S ≃ₜ A,
        (∀ u : S, (e u : MulAction.orbitRel.Quotient Q (Subtype solution)) =
          orbitMk (G := Q) (⟨P.sectionMap u,solved u u.property⟩ : Subtype solution)) ∧
        ∀ᶠ z : Subtype solution in 𝓝 ⟨x,hx⟩, ∃ hz : orbitMk (G := Q) z ∈ A,
          (e.symm ⟨orbitMk z,hz⟩ : U) = (P.coordinates (z : E)).2 :=
  (P.toTopologicalGerm (by norm_num)).exists_regular_orbit_chart
    hx groupChart one_mem chart_one identity compatible freeAt

end SolutionOrbitChart

end NonlinearHodge.PaperGeometry.HitchinSlice
