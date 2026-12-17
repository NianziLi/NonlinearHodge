import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinOrbitSlice

/-! # Local gauge quotients at points with finite stabilizer -/

noncomputable section

open Filter Set
open scoped Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

section InvariantSubset

variable {K U : Type*} [Group K] [MulAction K U]

/-- The action on an invariant open slice, before taking its orbit quotient. -/
def invariantSliceAction (S : Set U)
    (stable : ∀ (k : K) {u : U}, u ∈ S → k • u ∈ S) : MulAction K S where
  smul k u := ⟨k • (u : U), stable k u.property⟩
  one_smul u := Subtype.ext (one_smul K (u : U))
  mul_smul k h u := Subtype.ext (mul_smul k h (u : U))

end InvariantSubset

section FiniteStabilizer

variable {G X U : Type*}
  [Group G] [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace X] [TopologicalSpace U]
  [MulAction G X] [ProperSMul G X]

/-- Near the base point every transporter can be written as a point of
the prescribed identity neighborhood times a stabilizer element. -/
theorem exists_transporters_near_stabilizer (x : X)
    {W : Set G} (openW : IsOpen W) (oneW : 1 ∈ W) :
    ∃ N : Set X, IsOpen N ∧ x ∈ N ∧
      ∀ y ∈ N, ∀ z ∈ N, ∀ g : G, g • y = z →
        ∃ h : MulAction.stabilizer G x, ∃ w ∈ W, g = w * (h : G) := by
  let K := MulAction.stabilizer G x
  let WK : Set G := ⋃ h : K, (fun g : G => g * (h : G)⁻¹) ⁻¹' W
  have openWK : IsOpen WK :=
    isOpen_iUnion fun h => openW.preimage (continuous_id.mul continuous_const)
  have contains : ∀ g : G, g • x = x → g ∈ WK := by
    intro g hg
    apply mem_iUnion.2
    refine ⟨⟨g,MulAction.mem_stabilizer_iff.2 hg⟩,?_⟩
    change g * g⁻¹ ∈ W
    rwa [mul_inv_cancel]
  obtain ⟨N,hN,hx,transport⟩ := exists_transporter_neighborhood_of_stabilizer x openWK contains
  refine ⟨N,hN,hx,?_⟩
  intro y hy z hz g hg
  obtain ⟨h,hh⟩ := mem_iUnion.1 (transport y hy z hz g hg)
  exact ⟨h,g * (h : G)⁻¹,hh,by rw [mul_assoc,inv_mul_cancel,mul_one]⟩

variable (x : X) (u₀ : U)
  [Finite (MulAction.stabilizer G x)] [MulAction (MulAction.stabilizer G x) U]
  [ContinuousConstSMul (MulAction.stabilizer G x) U]

/-- At a finite stabilizer, an equivariant local solution product
gives a local chart on the actual orbit quotient with domain the
slice modulo the stabilizer. -/
theorem exists_finite_stabilizer_orbit_chart_with_germs
    (fixes : ∀ h : MulAction.stabilizer G x, h • u₀ = u₀)
    {window : Set U} (openWindow : IsOpen window) (inWindow : u₀ ∈ window)
    (slice : U → X) (coordinates : X → G × U) (slice_at : slice u₀ = x)
    (equivariant : ∀ h : MulAction.stabilizer G x,
      ∀ᶠ u in 𝓝 u₀, slice (h • u) = (h : G) • slice u)
    (slice_cont : ∀ᶠ u in 𝓝 u₀, ContinuousAt slice u)
    (coordinates_cont : ∀ᶠ z in 𝓝 x, ContinuousAt coordinates z)
    (left : ∀ᶠ z in 𝓝 x, (coordinates z).1 • slice (coordinates z).2 = z)
    (right : ∀ᶠ p : G × U in 𝓝 ((1 : G),u₀), coordinates (p.1 • slice p.2) = p) :
    ∃ S : Set U, ∃ Q : Set (MulAction.orbitRel.Quotient G X),
      IsOpen S ∧ u₀ ∈ S ∧ S ⊆ window ∧ IsOpen Q ∧ orbitMk (G := G) x ∈ Q ∧
      ∃ stable : ∀ (h : MulAction.stabilizer G x) {u : U}, u ∈ S → h • u ∈ S,
      letI := invariantSliceAction S stable
      ∃ e : MulAction.orbitRel.Quotient (MulAction.stabilizer G x) S ≃ₜ Q,
        (∀ u : S, (e (orbitMk u) : MulAction.orbitRel.Quotient G X) = orbitMk (slice u)) ∧
        (∀ (h : MulAction.stabilizer G x) u, u ∈ S → slice (h • u) = (h : G) • slice u) ∧
        (∀ u ∈ S, ∀ g : G, g • slice u = slice u →
          ∃ h : MulAction.stabilizer G x, (h : G) = g ∧ h • u = u) ∧
        ∀ u ∈ S,
          ContinuousAt coordinates (slice u) ∧
          (∀ᶠ z in 𝓝 (slice u), (coordinates z).1 • slice (coordinates z).2 = z) ∧
          (∀ᶠ p : G × U in 𝓝 ((1 : G),u), coordinates (p.1 • slice p.2) = p) := by
  classical
  let K := MulAction.stabilizer G x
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
  obtain ⟨N,hN,hxN,transporter⟩ := exists_transporters_near_stabilizer x hW h1
  have nearV : ∀ᶠ u in 𝓝 u₀, u ∈ V := hV.mem_nhds huV
  have nearWindow : ∀ᶠ u in 𝓝 u₀, u ∈ window := openWindow.mem_nhds inWindow
  have nearN : ∀ᶠ u in 𝓝 u₀, slice u ∈ N := by
    have h := hN.mem_nhds hxN
    rw [← slice_at] at h
    exact slice_cont.self_of_nhds.eventually h
  have nearEq : ∀ᶠ u in 𝓝 u₀, ∀ h : K, slice (h • u) = (h : G) • slice u :=
    Filter.eventually_all.2 equivariant
  obtain ⟨S₀,hS₀,hSopen,huS₀⟩ := eventually_nhds_iff.1
    (nearV.and (nearWindow.and (nearN.and (slice_cont.and nearEq))))
  let S : Set U := ⋂ h : K, (fun u : U => h • u) ⁻¹' S₀
  have openS : IsOpen S :=
    isOpen_iInter_of_finite fun h => hSopen.preimage (continuous_const_smul h)
  have uS : u₀ ∈ S := mem_iInter.2 fun h => by
    change h • u₀ ∈ S₀
    rwa [fixes h]
  have subS : S ⊆ S₀ := fun u hu => by
    have h : (1 : K) • u ∈ S₀ := mem_iInter.1 hu 1
    simpa only [one_smul] using h
  have invariant (h : K) {u : U} (hu : u ∈ S) : h • u ∈ S := by
    apply mem_iInter.2
    intro k
    change k • (h • u) ∈ S₀
    rw [← mul_smul]
    exact mem_iInter.1 hu (k*h)
  letI := invariantSliceAction S invariant
  letI : ContinuousConstSMul K S :=
    ⟨fun h => ((continuous_const_smul h).comp continuous_subtype_val).subtype_mk _⟩
  have onRect {g : G} {u : U} (hg : g ∈ W) (hu : u ∈ S) :
      coordinates (g • slice u) = (g,u) ∧ g • slice u ∈ A :=
    hprod (show (g,u) ∈ W ×ˢ V from ⟨hg,(hS₀ u (subS hu)).1⟩)
  have slice_contS : ContinuousOn slice S :=
    fun u hu => (hS₀ u (subS hu)).2.2.2.1.continuousWithinAt
  have equiv {h : K} {u : U} (hu : u ∈ S) : slice (h • u) = (h : G) • slice u :=
    (hS₀ u (subS hu)).2.2.2.2 h
  have slice_near {u : U} (hu : u ∈ S) : slice u ∈ N := (hS₀ u (subS hu)).2.2.1
  have transportInSlice {u v : U} (hu : u ∈ S) (hv : v ∈ S)
      {g : G} (hg : g • slice v = slice u) : ∃ k : K, (k : G) = g ∧ k • v = u := by
    obtain ⟨k,w,hw,fact⟩ := transporter (slice v) (slice_near hv) (slice u) (slice_near hu) g hg
    have e : w • slice (k • v) = slice u := by
      rw [equiv hv,← mul_smul,← fact]
      exact hg
    have moved := (onRect hw (invariant k hv)).1
    have base := (onRect h1 hu).1
    rw [e] at moved
    rw [one_smul] at base
    have pair : (w,k • v) = (1,u) := moved.symm.trans base
    have eqw : w = 1 := congrArg Prod.fst pair
    exact ⟨k,by rw [fact,eqw,one_mul],congrArg Prod.snd pair⟩
  have sameOrbit (u v : S) :
      orbitMk (G := G) (slice u) = orbitMk (slice v) ↔
        orbitMk (G := K) u = orbitMk v := by
    constructor
    · intro eq
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact' eq))
      obtain ⟨k,_,hk⟩ := transportInSlice u.property v.property hg
      exact orbitMk_eq_of_smul (Subtype.ext hk : k • v = u)
    · intro eq
      obtain ⟨k,hk⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact' eq))
      have h : k • (v : U) = (u : U) := congrArg Subtype.val hk
      exact orbitMk_eq_of_smul ((equiv v.property).symm.trans (congrArg slice h))
  let Q := (orbitMk (G := G) (X := X) ∘ slice) '' S
  let localDomain (B : Set U) := A ∩ coordinates ⁻¹' (W ×ˢ B)
  have openDomain {B : Set U} (hB : IsOpen B) : IsOpen (localDomain B) :=
    contA.isOpen_inter_preimage hA (hW.prod hB)
  have image_eq {B : Set U} (hB : B ⊆ S) :
      orbitMk (G := G) '' localDomain B = (orbitMk (G := G) ∘ slice) '' B := by
    ext b
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(coordinates y).2, hy.2.2, (orbitMk_eq_of_smul (hAA y hy.1).2).symm⟩
    · rintro ⟨u,hu,rfl⟩
      have p := onRect h1 (hB hu)
      refine ⟨slice u, ⟨?_,?_⟩, rfl⟩
      · simpa only [one_smul] using p.2
      · have c : coordinates (slice u) = (1,u) := by simpa only [one_smul] using p.1
        change coordinates (slice u) ∈ W ×ˢ B
        rw [c]
        exact ⟨h1,hu⟩
  have openQ : IsOpen Q := by
    rw [show Q = orbitMk (G := G) '' localDomain S from (image_eq Subset.rfl).symm]
    exact isOpenMap_orbitMk _ (openDomain openS)
  let q : S → MulAction.orbitRel.Quotient K S := orbitMk (G := K)
  have qOpen : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  let lift : S → Q := fun u => ⟨orbitMk (slice u),⟨u,u.property,rfl⟩⟩
  let f : MulAction.orbitRel.Quotient K S → Q :=
    Quotient.lift lift (fun a b h => Subtype.ext ((sameOrbit a b).2 (Quotient.sound' h)))
  have eval (u : S) : f (q u) = lift u := rfl
  have hf : Function.Bijective f := by
    constructor
    · intro a b eq
      obtain ⟨u,rfl⟩ := qOpen.surjective a
      obtain ⟨v,rfl⟩ := qOpen.surjective b
      exact (sameOrbit u v).1 (congrArg Subtype.val eq)
    · rintro ⟨b,⟨u,hu,rfl⟩⟩
      exact ⟨q ⟨u,hu⟩,rfl⟩
  have liftCont : Continuous lift :=
    ((continuous_orbitMk.comp_continuousOn slice_contS).restrict).subtype_mk _
  have fc : Continuous f := qOpen.continuous_comp_iff.1 liftCont
  have fo : IsOpenMap f := by
    intro B hB
    let B' := (Subtype.val : S → U) '' (q ⁻¹' B)
    have openB' : IsOpen B' := openS.isOpenMap_subtype_val _ (hB.preimage qOpen.continuous)
    have subB : B' ⊆ S := fun _ ⟨u,_,eq⟩ => eq ▸ u.property
    have hOp : IsOpen ((orbitMk (G := G) ∘ slice) '' B') := by
      rw [← image_eq subB]
      exact isOpenMap_orbitMk _ (openDomain openB')
    have eq : f '' B = (Subtype.val : Q → MulAction.orbitRel.Quotient G X) ⁻¹'
        ((orbitMk (G := G) ∘ slice) '' B') := by
      ext b
      constructor
      · rintro ⟨p,hp,rfl⟩
        obtain ⟨u,rfl⟩ := qOpen.surjective p
        exact ⟨u,⟨u,hp,rfl⟩,rfl⟩
      · rintro ⟨_,⟨u,hu,rfl⟩,eq⟩
        exact ⟨q u,hu,Subtype.ext eq⟩
    rw [eq]
    exact hOp.preimage continuous_subtype_val
  let e := Equiv.ofBijective f hf
  refine ⟨S,Q,openS,uS,(fun u hu => (hS₀ u (subS hu)).2.1),openQ,⟨u₀,uS,?_⟩,
    invariant,?_⟩
  · change orbitMk (G := G) (slice u₀) = orbitMk x
    rw [slice_at]
  · refine ⟨⟨e,fc,e.continuous_symm_iff.2 fo⟩, (fun _ => rfl),
      (fun _ _ hu => equiv hu), (fun _ hu _ hg => transportInSlice hu hu hg), ?_⟩
    intro u hu
    have hs : slice u ∈ A := by simpa only [one_smul] using (onRect h1 hu).2
    refine ⟨(hAA _ hs).1, (show ∀ᶠ z in 𝓝 (slice u), z ∈ A from hA.mem_nhds hs).mono
      (fun z hz => (hAA z hz).2), ?_⟩
    have hr : W ×ˢ S ∈ 𝓝 ((1 : G),u) := (hW.prod openS).mem_nhds ⟨h1,hu⟩
    filter_upwards [hr] with p hp
    exact (onRect hp.1 hp.2).1

/-- The underlying open chart of the finite-stabilizer orbit quotient. -/
theorem exists_finite_stabilizer_orbit_chart
    (fixes : ∀ h : MulAction.stabilizer G x, h • u₀ = u₀)
    {window : Set U} (openWindow : IsOpen window) (inWindow : u₀ ∈ window)
    (slice : U → X) (coordinates : X → G × U) (slice_at : slice u₀ = x)
    (equivariant : ∀ h : MulAction.stabilizer G x,
      ∀ᶠ u in 𝓝 u₀, slice (h • u) = (h : G) • slice u)
    (slice_cont : ∀ᶠ u in 𝓝 u₀, ContinuousAt slice u)
    (coordinates_cont : ∀ᶠ z in 𝓝 x, ContinuousAt coordinates z)
    (left : ∀ᶠ z in 𝓝 x, (coordinates z).1 • slice (coordinates z).2 = z)
    (right : ∀ᶠ p : G × U in 𝓝 ((1 : G),u₀), coordinates (p.1 • slice p.2) = p) :
    ∃ S : Set U, ∃ Q : Set (MulAction.orbitRel.Quotient G X),
      IsOpen S ∧ u₀ ∈ S ∧ S ⊆ window ∧ IsOpen Q ∧ orbitMk (G := G) x ∈ Q ∧
      ∃ stable : ∀ (h : MulAction.stabilizer G x) {u : U}, u ∈ S → h • u ∈ S,
      letI := invariantSliceAction S stable
      ∃ e : MulAction.orbitRel.Quotient (MulAction.stabilizer G x) S ≃ₜ Q,
        ∀ u : S, (e (orbitMk u) : MulAction.orbitRel.Quotient G X) = orbitMk (slice u) := by
  obtain ⟨S,Q,hS,hu,hW,hQ,hx,stable,e,rep,_⟩ :=
    exists_finite_stabilizer_orbit_chart_with_germs x u₀ fixes openWindow inWindow
      slice coordinates slice_at equivariant slice_cont coordinates_cont left right
  exact ⟨S,Q,hS,hu,hW,hQ,hx,stable,e,rep⟩

end FiniteStabilizer

section SolutionProduct

variable {𝕜 : Type*} [RCLike 𝕜]
variable {G U E Q : Type*}
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Group Q] [TopologicalSpace Q] [ContinuousMul Q]
  {solution : E → Prop} [MulAction Q (Subtype solution)] [ProperSMul Q (Subtype solution)]

/-- The implicit solution product gives the finite-stabilizer
quotient chart when the stabilizer preserves its section germ. -/
theorem SolutionProduct.exists_finite_orbit_chart
    {act : G × E → E} {x : E} {tangent : U →L[𝕜] E}
    (P : SolutionProduct 2 act solution x tangent) (hx : solution x)
    [Finite (MulAction.stabilizer Q (⟨x,hx⟩ : Subtype solution))]
    [MulAction (MulAction.stabilizer Q (⟨x,hx⟩ : Subtype solution)) U]
    [ContinuousConstSMul (MulAction.stabilizer Q (⟨x,hx⟩ : Subtype solution)) U]
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0)
    (identity : ∀ z, act (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      ((groupChart.symm a • z : Subtype solution) : E) = act (a,(z : E)))
    (fixes : ∀ h : MulAction.stabilizer Q (⟨x,hx⟩ : Subtype solution), h • (0 : U) = 0)
    (equivariant :
      ∀ h : MulAction.stabilizer Q (⟨x,hx⟩ : Subtype solution), ∀ᶠ u in 𝓝 (0 : U),
        ∀ hu : solution (P.sectionMap u), P.sectionMap (h • u) =
          (((h : Q) • (⟨P.sectionMap u,hu⟩ : Subtype solution) : Subtype solution) : E)) :
    ∃ S : Set U, ∃ A : Set (MulAction.orbitRel.Quotient Q (Subtype solution)),
      IsOpen S ∧ 0 ∈ S ∧ IsOpen A ∧ orbitMk (G := Q) (⟨x,hx⟩ : Subtype solution) ∈ A ∧
      ∃ solved : ∀ u ∈ S, solution (P.sectionMap u),
      ∃ stable : ∀ (h : MulAction.stabilizer Q (⟨x,hx⟩ : Subtype solution)) {u : U},
        u ∈ S → h • u ∈ S,
      letI := invariantSliceAction S stable
      ∃ e : MulAction.orbitRel.Quotient (MulAction.stabilizer Q (⟨x,hx⟩ : Subtype solution)) S ≃ₜ A,
        ∀ u : S, (e (orbitMk u) : MulAction.orbitRel.Quotient Q (Subtype solution)) =
          orbitMk (G := Q) (⟨P.sectionMap u,solved u u.property⟩ : Subtype solution) := by
  obtain ⟨window,slice,coordinates,hW,h0,solved,value,slice_at,_,slice_cont,coordinates_cont,left,right⟩ :=
    P.exists_group_coordinate_germ hx groupChart one_mem chart_one identity compatible
  have nearW : ∀ᶠ u in 𝓝 (0 : U), u ∈ window := hW.mem_nhds h0
  have equiv : ∀ h : MulAction.stabilizer Q (⟨x,hx⟩ : Subtype solution),
      ∀ᶠ u in 𝓝 (0 : U), slice (h • u) = (h : Q) • slice u := by
    intro h
    have cont := (continuous_const_smul h).continuousAt (x := (0 : U))
    have near : Tendsto (fun u : U => h • u) (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt, fixes h] using cont
    filter_upwards [equivariant h,nearW,near.eventually nearW] with u he hu hv
    apply Subtype.ext
    have e₁ : slice u = ⟨P.sectionMap u,solved u hu⟩ := Subtype.ext (value u hu)
    rw [e₁,value (h • u) hv]
    exact he (solved u hu)
  obtain ⟨S,A,hS,h0S,sub,hA,hxA,stable,e,he⟩ :=
    exists_finite_stabilizer_orbit_chart (⟨x,hx⟩ : Subtype solution) 0 fixes hW h0
      slice coordinates slice_at equiv slice_cont coordinates_cont left right
  letI := invariantSliceAction S stable
  refine ⟨S,A,hS,h0S,hA,hxA,fun u hu => solved u (sub hu),stable,e,?_⟩
  intro u
  rw [he]
  exact congrArg (orbitMk (G := Q)) (Subtype.ext (value u (sub u.property)))

end SolutionProduct

end NonlinearHodge.PaperGeometry.HitchinSlice
