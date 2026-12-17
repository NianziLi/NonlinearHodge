import Mathlib

noncomputable section
open Set Topology
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X Y G : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [TopologicalSpace Y] [Group G]

def actionMap (ρ : G →* (Y ≃ₜ Y)) (g : G) : C(Y,Y) := ⟨ρ g,(ρ g).continuous⟩

abbrev actionTopology (ρ : G →* (Y ≃ₜ Y)) : TopologicalSpace G :=
  TopologicalSpace.induced (actionMap ρ) inferInstance

/-- Local identifications of each fiber of f with Y, related on overlaps by
an element of the given faithful action. -/
structure FrameAtlas (ρ : G →* (Y ≃ₜ Y)) (f : X → S) where
  hρ : Function.Injective ρ
  hf : Continuous f
  U : S → Set S
  hU : ∀ i, IsOpen (U i)
  hcover : ∀ i, i ∈ U i
  j : S → S → Y → X
  r : S → X → Y
  hj : ∀ i, ContinuousOn (fun p : S × Y => j i p.1 p.2) (U i ×ˢ univ)
  hr : ∀ i, ContinuousOn (r i) (f ⁻¹' U i)
  hov : ∀ i, ∀ s ∈ U i, ∀ y, f (j i s y) = s
  hl : ∀ i, ∀ s ∈ U i, ∀ y, r i (j i s y) = y
  hi : ∀ i x, f x ∈ U i → j i (f x) (r i x) = x
  ht : ∀ i l, ∀ s ∈ U i ∩ U l, ∃ g : G, ∀ y, j i s (ρ g y) = j l s y

namespace FrameAtlas
variable {ρ : G →* (Y ≃ₜ Y)} {f : X → S} (A : FrameAtlas ρ f)

abbrev Frame := {p : S × C(Y,X) // ∃ i, p.1 ∈ A.U i ∧
  ∃ g : G, ∀ y, p.2 y = A.j i p.1 (ρ g y)}

def proj (p : A.Frame) := p.val.1

def ev (p : A.Frame × Y) := p.1.val.2 p.2

def act (p : A.Frame) (g : G) : A.Frame := by
  refine ⟨(p.val.1,⟨fun y => p.val.2 (ρ g y),p.val.2.continuous.comp (ρ g).continuous⟩),?_⟩
  obtain ⟨i,hi,k,hk⟩ := p.property
  refine ⟨i,hi,k*g,fun y => ?_⟩
  rw [map_mul]
  exact hk (ρ g y)

def sec (i : S) (s : A.U i) : A.Frame := by
  have h : Continuous (A.j i s.val) :=
    (A.hj i).comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨s.property,mem_univ _⟩)
  refine ⟨(s.val,⟨_,h⟩),i,s.property,1,fun y => ?_⟩
  rw [map_one]
  rfl

theorem frame_ext {p q : A.Frame} (hs : A.proj p = A.proj q)
    (he : ∀ y, p.val.2 y = q.val.2 y) : p = q :=
  Subtype.ext (Prod.ext hs (ContinuousMap.ext he))

theorem act_apply (p : A.Frame) (g : G) (y : Y) :
    (A.act p g).val.2 y = p.val.2 (ρ g y) := rfl

theorem proj_act (p : A.Frame) (g : G) : A.proj (A.act p g) = A.proj p := rfl

theorem act_one (p : A.Frame) : A.act p 1 = p := by
  refine A.frame_ext ?_ ?_
  · rfl
  intro y
  rw [A.act_apply,map_one]
  rfl

theorem act_mul (p : A.Frame) (g k : G) : A.act p (g*k) = A.act (A.act p g) k := by
  refine A.frame_ext ?_ ?_
  · rfl
  intro y
  rw [A.act_apply,map_mul]
  rfl

theorem sec_apply (i : S) (s : A.U i) (y : Y) :
    (A.sec i s).val.2 y = A.j i s.val y := rfl

theorem proj_sec (i : S) (s : A.U i) : A.proj (A.sec i s) = s.val := rfl

theorem surj : Function.Surjective A.proj :=
  fun s => ⟨A.sec s ⟨s,A.hcover s⟩,rfl⟩

theorem ev_over (p : A.Frame) (y : Y) : f (p.val.2 y) = A.proj p := by
  obtain ⟨i,hs,g,hg⟩ := p.property
  rw [hg]
  exact A.hov i _ hs _

theorem inj (p : A.Frame) : Function.Injective p.val.2 := by
  obtain ⟨i,hs,g,hg⟩ := p.property
  intro y z he
  have eq := congrArg (A.r i) he
  rw [hg,hg,A.hl i _ hs,A.hl i _ hs] at eq
  exact (ρ g).injective eq

theorem free (p : A.Frame) : Function.Injective (A.act p) := by
  intro g k he
  apply A.hρ
  apply Homeomorph.ext
  intro y
  apply A.inj p
  exact congrArg (fun q : A.Frame => q.val.2 y) he

theorem represent (i : S) (p : A.Frame) (hp : A.proj p ∈ A.U i) :
    ∃ g : G, A.act (A.sec i ⟨A.proj p,hp⟩) g = p := by
  obtain ⟨l,hl,g,hg⟩ := p.property
  obtain ⟨k,hk⟩ := A.ht i l (A.proj p) ⟨hp,hl⟩
  refine ⟨k*g,A.frame_ext rfl ?_⟩
  intro y
  rw [A.act_apply,A.sec_apply,map_mul,hg]
  exact hk (ρ g y)

theorem transitive (p q : A.Frame) (h : A.proj p = A.proj q) : ∃ g, A.act p g = q := by
  let i := A.proj p
  obtain ⟨k,hk⟩ := A.represent i p (A.hcover _)
  obtain ⟨g,hg⟩ := A.represent i q (show A.proj q ∈ A.U i by rw [← h]; exact A.hcover _)
  refine ⟨k⁻¹*g,?_⟩
  have hh : A.sec i ⟨A.proj p,A.hcover _⟩ =
      A.sec i ⟨A.proj q,by rw [← h]; exact A.hcover _⟩ := congrArg (A.sec i) (Subtype.ext h)
  rw [← hk,← A.act_mul,mul_inv_cancel_left,hh]
  exact hg

theorem continuous_proj : Continuous A.proj := continuous_subtype_val.fst

theorem continuous_sec (i : S) : Continuous (A.sec i) := by
  have hc : Continuous (fun p : A.U i => (A.sec i p).val.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (A.hj i).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property,mem_univ _⟩)
  exact (continuous_subtype_val.prodMk hc).subtype_mk (fun p => (A.sec i p).property)

variable [LocallyCompactSpace Y]

theorem continuous_ev : Continuous A.ev :=
  (continuous_subtype_val.comp continuous_fst).snd.eval continuous_snd

end FrameAtlas

theorem action_inducing (ρ : G →* (Y ≃ₜ Y)) :
    letI := actionTopology ρ
    IsInducing (actionMap ρ) := by
  let : TopologicalSpace G := actionTopology ρ
  exact ⟨rfl⟩

theorem action_continuous [LocallyCompactSpace Y] (ρ : G →* (Y ≃ₜ Y)) :
    letI := actionTopology ρ
    Continuous (fun p : G × Y => ρ p.1 p.2) := by
  let : TopologicalSpace G := actionTopology ρ
  exact ((action_inducing ρ).continuous.comp continuous_fst).eval continuous_snd

/-- On a compact Hausdorff fiber, compact-open convergence also controls
the inverse, by complementing the two sets in a subbasic neighborhood. -/
theorem action_topologicalGroup [CompactSpace Y] [T2Space Y] (ρ : G →* (Y ≃ₜ Y)) :
    letI := actionTopology ρ
    IsTopologicalGroup G := by
  let : TopologicalSpace G := actionTopology ρ
  have mul : Continuous (fun p : G × G => p.1 * p.2) := by
    apply (action_inducing ρ).continuous_iff.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    have h : Continuous (fun p : (G × G) × Y => ρ p.1.1 (ρ p.1.2 p.2)) :=
      (action_continuous ρ).comp (continuous_fst.fst.prodMk
        ((action_continuous ρ).comp (continuous_fst.snd.prodMk continuous_snd)))
    refine h.congr ?_
    intro p
    change ρ p.1.1 (ρ p.1.2 p.2) = ρ (p.1.1 * p.1.2) p.2
    rw [map_mul]
    rfl
  have inv : Continuous (fun g : G => g⁻¹) := by
    apply (action_inducing ρ).continuous_iff.mpr
    apply ContinuousMap.continuous_compactOpen.mpr
    intro K hK U hU
    have eq : {g : G | MapsTo (actionMap ρ g⁻¹) K U} =
        actionMap ρ ⁻¹' {v : C(Y,Y) | MapsTo v Uᶜ Kᶜ} := by
      ext g
      change MapsTo (ρ g⁻¹) K U ↔ MapsTo (ρ g) Uᶜ Kᶜ
      rw [map_inv]
      change MapsTo (ρ g).symm K U ↔ _
      constructor
      · intro hm y hy hy'
        exact hy (by simpa using hm hy')
      · intro hm y hy
        by_contra hn
        exact hm hn (by simpa)
    change IsOpen {g : G | MapsTo (actionMap ρ g⁻¹) K U}
    rw [eq]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo hU.isClosed_compl.isCompact
      hK.isClosed.isOpen_compl).preimage (action_inducing ρ).continuous
  exact { continuous_mul := mul, continuous_inv := inv }

namespace FrameAtlas
variable {ρ : G →* (Y ≃ₜ Y)} {f : X → S} (A : FrameAtlas ρ f)

open scoped Classical in
def fiberCoord (i : S) (p : A.Frame) : G :=
  if hp : A.proj p ∈ A.U i then (A.represent i p hp).choose else 1

theorem fiberCoord_spec (i : S) (p : A.Frame) (hp : A.proj p ∈ A.U i) :
    A.act (A.sec i ⟨A.proj p,hp⟩) (A.fiberCoord i p) = p := by
  rw [fiberCoord,dite_eq_left hp]
  exact (A.represent i p hp).choose_spec

theorem fiberCoord_apply (i : S) (p : A.Frame) (hp : A.proj p ∈ A.U i) (y : Y) :
    ρ (A.fiberCoord i p) y = A.r i (p.val.2 y) := by
  have h := congrArg (fun q : A.Frame => q.val.2 y) (A.fiberCoord_spec i p hp)
  change A.j i (A.proj p) (ρ (A.fiberCoord i p) y) = p.val.2 y at h
  rw [← h,A.hl i _ hp]

theorem fiberCoord_act (i : S) (p : A.Frame) (hp : A.proj p ∈ A.U i) (g : G) :
    A.fiberCoord i (A.act p g) = A.fiberCoord i p * g := by
  apply A.free (A.sec i ⟨A.proj p,hp⟩)
  rw [A.act_mul,A.fiberCoord_spec i p hp]
  exact A.fiberCoord_spec i (A.act p g) hp

open scoped Classical in
def unpack (i : S) (v : S × G) : A.Frame :=
  if hs : v.1 ∈ A.U i then A.act (A.sec i ⟨v.1,hs⟩) v.2
  else A.act (A.sec v.1 ⟨v.1,A.hcover v.1⟩) v.2

theorem unpack_eq (i : S) (v : S × G) (hv : v.1 ∈ A.U i) :
    A.unpack i v = A.act (A.sec i ⟨v.1,hv⟩) v.2 := by
  rw [unpack,dite_eq_left hv]

theorem fiberCoord_unpack (i : S) (v : S × G) (hv : v.1 ∈ A.U i) :
    A.fiberCoord i (A.unpack i v) = v.2 := by
  rw [A.unpack_eq i v hv]
  apply A.free (A.sec i ⟨v.1,hv⟩)
  exact A.fiberCoord_spec i (A.act (A.sec i ⟨v.1,hv⟩) v.2) hv

variable [LocallyCompactSpace Y]

theorem continuous_act :
    letI := actionTopology ρ
    Continuous (fun p : A.Frame × G => A.act p.1 p.2) := by
  let : TopologicalSpace G := actionTopology ρ
  have hc : Continuous (fun p : A.Frame × G => (A.act p.1 p.2).val.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact A.continuous_ev.comp (continuous_fst.fst.prodMk
      ((action_continuous ρ).comp (continuous_fst.snd.prodMk continuous_snd)))
  exact ((A.continuous_proj.comp continuous_fst).prodMk hc).subtype_mk
    (fun p => (A.act p.1 p.2).property)

theorem continuousOn_fiberCoord (i : S) :
    letI := actionTopology ρ
    ContinuousOn (A.fiberCoord i) (A.proj ⁻¹' A.U i) := by
  let : TopologicalSpace G := actionTopology ρ
  apply (action_inducing ρ).continuousOn_iff.mpr
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  have hm : MapsTo A.ev ((A.proj ⁻¹' A.U i) ×ˢ univ) (f ⁻¹' A.U i) := by
    intro p hp
    change f (p.1.val.2 p.2) ∈ A.U i
    rw [A.ev_over]
    exact hp.1
  apply ((A.hr i).comp A.continuous_ev.continuousOn hm).congr
  intro p hp
  exact A.fiberCoord_apply i _ hp.1 p.2

theorem continuousOn_unpack (i : S) :
    letI := actionTopology ρ
    ContinuousOn (A.unpack i) (A.U i ×ˢ univ) := by
  let : TopologicalSpace G := actionTopology ρ
  apply continuousOn_iff_continuous_domRestrict.mpr
  let U := A.U i ×ˢ (univ : Set G)
  let k := fun v : U => (⟨v.val.1,v.property.1⟩ : A.U i)
  have hk : Continuous k := continuous_subtype_val.fst.subtype_mk _
  have h := A.continuous_act.comp
    (((A.continuous_sec i).comp hk).prodMk continuous_subtype_val.snd)
  exact h.congr fun v => (A.unpack_eq i v.val v.property.1).symm

/-- Local principal coordinates on the space of actual fiber maps. -/
def triv (i : S) :
    letI := actionTopology ρ
    OpenPartialHomeomorph A.Frame (S × G) := by
  letI := actionTopology ρ
  exact
    { toFun := fun p => (A.proj p,A.fiberCoord i p)
      invFun := A.unpack i
      source := A.proj ⁻¹' A.U i
      target := A.U i ×ˢ univ
      map_source' := fun _ hp => ⟨hp,mem_univ _⟩
      map_target' := by
        intro v hv
        change A.proj (A.unpack i v) ∈ A.U i
        rw [A.unpack_eq i v hv.1]
        exact hv.1
      left_inv' := by
        intro p hp
        rw [A.unpack_eq i (A.proj p,A.fiberCoord i p) hp]
        exact A.fiberCoord_spec i p hp
      right_inv' := by
        intro v hv
        refine Prod.ext ?_ (A.fiberCoord_unpack i v hv.1)
        change A.proj (A.unpack i v) = v.1
        rw [A.unpack_eq i v hv.1]
        rfl
      open_source := (A.hU i).preimage A.continuous_proj
      open_target := (A.hU i).prod isOpen_univ
      continuousOn_toFun := A.continuous_proj.continuousOn.prodMk (A.continuousOn_fiberCoord i)
      continuousOn_invFun := A.continuousOn_unpack i }

theorem triv_source (i : S) :
    letI := actionTopology ρ
    (A.triv i).source = A.proj ⁻¹' A.U i := rfl

theorem triv_target (i : S) :
    letI := actionTopology ρ
    (A.triv i).target = A.U i ×ˢ univ := rfl

theorem triv_fst (i : S) (p : A.Frame) :
    letI := actionTopology ρ
    (A.triv i p).1 = A.proj p := rfl

theorem triv_act (i : S) (p : A.Frame) (hp : A.proj p ∈ A.U i) (g : G) :
    letI := actionTopology ρ
    (A.triv i (A.act p g)).2 = (A.triv i p).2 * g := A.fiberCoord_act i p hp g

theorem triv_symm (i : S) (v : S × G) (hv : v.1 ∈ A.U i) :
    letI := actionTopology ρ
    (A.triv i).symm v = A.act (A.sec i ⟨v.1,hv⟩) v.2 := A.unpack_eq i v hv

/-- The compact-open frame projection is onto and locally a principal product. -/
theorem frameTopology :
    letI := actionTopology ρ
    Continuous A.proj ∧ Function.Surjective A.proj ∧
      Continuous (fun v : A.Frame × G => A.act v.1 v.2) ∧
      (∀ p, A.act p 1 = p) ∧
      (∀ p g k, A.act p (g*k) = A.act (A.act p g) k) ∧
      (∀ p g, A.proj (A.act p g) = A.proj p) ∧
      (∀ p q, A.proj p = A.proj q → ∃! g, A.act p g = q) ∧
      ∀ i, ∃ t : OpenPartialHomeomorph A.Frame (S × G),
        t.source = A.proj ⁻¹' A.U i ∧ t.target = A.U i ×ˢ univ ∧
        (∀ p, (t p).1 = A.proj p) ∧
        ∀ p, A.proj p ∈ A.U i → ∀ g, (t (A.act p g)).2 = (t p).2 * g := by
  let : TopologicalSpace G := actionTopology ρ
  refine ⟨A.continuous_proj,A.surj,A.continuous_act,A.act_one,A.act_mul,A.proj_act,
    ?_,fun i => ⟨A.triv i,rfl,rfl,A.triv_fst i,A.triv_act i⟩⟩
  intro p q hp
  obtain ⟨g,hg⟩ := A.transitive p q hp
  exact ⟨g,hg,fun k hk => A.free p (hk.trans hg.symm)⟩

end FrameAtlas
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
