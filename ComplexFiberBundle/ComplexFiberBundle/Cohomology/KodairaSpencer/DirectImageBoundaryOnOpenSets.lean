import ComplexFiberBundle.Cohomology.KodairaSpencer.BoundaryCohomologySheaves

noncomputable section
open Filter TopologicalSpace
open scoped Topology
open NzLean.HolomorphicConnections.LerayEdge
namespace NzLean.HolomorphicConnections.DirectImageBoundaryOnOpenSets
universe u

/-- A holomorphic fibration in adapted coordinates. The preferred chart
at each point presents its tangent fiber by the model vector space.
The changes of charts are complex differentiable on their overlaps.
The geometric property of the fibration used here is its local
holomorphic projection form. -/
structure Fibration (X S B W : Type u) [TopologicalSpace X] [TopologicalSpace S]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] where
  f : X → S
  cont : Continuous f
  cs : S → OpenPartialHomeomorph S B
  cx : X → OpenPartialHomeomorph X (B × W)
  memS : ∀ s, s ∈ (cs s).source
  memX : ∀ x, x ∈ (cx x).source
  dS : ∀ a b s, s ∈ (cs a).source → s ∈ (cs b).source →
    DifferentiableAt ℂ (fun z : B => cs b ((cs a).symm z)) (cs a s)
  dX : ∀ a b x, x ∈ (cx a).source → x ∈ (cx b).source →
    DifferentiableAt ℂ (fun z : B × W => cx b ((cx a).symm z)) (cx a x)
  maps : ∀ a x, x ∈ (cx a).source → f x ∈ (cs (f a)).source
  adapt : ∀ a x, x ∈ (cx a).source → (cx a x).1 = cs (f a) (f x)

variable {X S B W : Type u} [TopologicalSpace X] [TopologicalSpace S]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

namespace Fibration

variable (p : Fibration X S B W)

def pre (V : Opens S) : Opens X :=
  ⟨p.f ⁻¹' (V : Set S), V.isOpen.preimage p.cont⟩

theorem pre_mono {U V : Opens S} (h : U ≤ V) : p.pre U ≤ p.pre V := by
  intro x hx
  exact h (show p.f x ∈ U from hx)

def baseChange (a s : S) : B →L[ℂ] B :=
  fderiv ℂ (fun z : B => p.cs s ((p.cs a).symm z)) (p.cs a s)

def totalChange (a x : X) : (B × W) →L[ℂ] (B × W) :=
  fderiv ℂ (fun z : B × W => p.cx x ((p.cx a).symm z)) (p.cx a x)

/-- The chain rule identifies the first row of the tangent transition
with the transition of the pulled-back base tangent bundle. -/
theorem firstRow (a x : X) (hx : x ∈ (p.cx a).source) (v : B × W) :
    (p.totalChange a x v).1 = p.baseChange (p.f a) (p.f x) v.1 := by
  let e := p.cx a
  let d := p.cx x
  let b := p.cs (p.f a)
  let c := p.cs (p.f x)
  let A : B × W → B × W := fun z => d (e.symm z)
  let D : B → B := fun z => c (b.symm z)
  let L : (B × W) →L[ℂ] B := ContinuousLinearMap.fst ℂ B W
  have hL : L (e x) = b (p.f x) := p.adapt a x hx
  have ha : DifferentiableAt ℂ A (e x) := p.dX a x x hx (p.memX x)
  have hd : DifferentiableAt ℂ D (L (e x)) := by
    rw [hL]
    exact p.dS (p.f a) (p.f x) (p.f x) (p.maps a x hx) (p.memS _)
  have heq : D ∘ L =ᶠ[𝓝 (e x)] L ∘ A := by
    have h₁ : ∀ᶠ z in 𝓝 (e x), z ∈ e.target :=
      e.open_target.mem_nhds (e.map_source hx)
    have h₂ : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ d.source := by
      have hc : ContinuousAt e.symm (e x) := e.symm.continuousAt (e.map_source hx)
      have hmem : e.symm (e x) ∈ d.source := by
        rw [e.left_inv hx]
        exact p.memX x
      exact hc.preimage_mem_nhds (d.open_source.mem_nhds hmem)
    refine (h₁.and h₂).mono ?_
    intro z hz
    have hm : e.symm z ∈ e.source := e.map_target hz.1
    have hfirst : z.1 = b (p.f (e.symm z)) := by
      have h : (e (e.symm z)).1 = b (p.f (e.symm z)) := p.adapt a _ hm
      rw [e.right_inv hz.1] at h
      exact h
    change c (b.symm z.1) = (d (e.symm z)).1
    rw [hfirst, b.left_inv (p.maps a _ hm)]
    exact (p.adapt x _ hz.2).symm
  have h₁ : HasFDerivAt (L ∘ A) (L.comp (fderiv ℂ A (e x))) (e x) :=
    L.hasFDerivAt.comp (e x) ha.hasFDerivAt
  have h₂ : HasFDerivAt (D ∘ L) ((fderiv ℂ D (L (e x))).comp L) (e x) :=
    hd.hasFDerivAt.comp (e x) L.hasFDerivAt
  have h := (h₁.congr_of_eventuallyEq heq).unique h₂
  rw [hL] at h
  exact congrArg (fun m : (B × W) →L[ℂ] B => m v) h

/-- Holomorphic vector fields in the base chart at s, written in the
preferred frame at every evaluation point. -/
def TS (s : S) : AddSubgroup (S → B) where
  carrier := {v | ∃ (U : Opens S) (g : B → B), s ∈ U ∧
    ∀ t ∈ U, t ∈ (p.cs s).source ∧ DifferentiableAt ℂ g (p.cs s t) ∧
      v t = p.baseChange s t (g (p.cs s t))}
  zero_mem' := by
    let U : Opens S := ⟨(p.cs s).source,(p.cs s).open_source⟩
    refine ⟨U,fun _ => 0,p.memS s,?_⟩
    intro t ht
    refine ⟨ht,?_,(map_zero (p.baseChange s t)).symm⟩
    apply differentiableAt_const
  add_mem' := by
    rintro v w ⟨U,g,hu,hg⟩ ⟨V,k,hv,hk⟩
    refine ⟨U ⊓ V,fun z => g z + k z,⟨hu,hv⟩,?_⟩
    intro t ht
    obtain ⟨hm,dg,eg⟩ := hg t ht.1
    obtain ⟨_,dk,ek⟩ := hk t ht.2
    refine ⟨hm,dg.add dk,?_⟩
    change v t + w t = p.baseChange s t (g (p.cs s t) + k (p.cs s t))
    rw [eg,ek,map_add]
  neg_mem' := by
    rintro v ⟨U,g,hu,hg⟩
    refine ⟨U,fun z => -g z,hu,?_⟩
    intro t ht
    obtain ⟨hm,dg,eg⟩ := hg t ht
    refine ⟨hm,dg.neg,?_⟩
    change -v t = p.baseChange s t (-g (p.cs s t))
    rw [eg,map_neg]

/-- Local generators in the holomorphic frames of TX. The two
coefficient functions are the base and fiber components. -/
def totalSpan (U : Opens X) : AddSubgroup (X → B × W) :=
  AddSubgroup.closure {t | ∃ (a : X) (g : B × W → B) (k : B × W → W),
    ∀ y ∈ U, y ∈ (p.cx a).source ∧
      DifferentiableAt ℂ g (p.cx a y) ∧ DifferentiableAt ℂ k (p.cx a y) ∧
      t y = p.totalChange a y (g (p.cx a y),k (p.cx a y))}

/-- Local generators of f*TS. Their coefficients are holomorphic
functions of both the base and the fiber coordinates. -/
def pullSpan (U : Opens X) : AddSubgroup (X → B) :=
  AddSubgroup.closure {t | ∃ (a : X) (g : B × W → B),
    ∀ y ∈ U, y ∈ (p.cx a).source ∧ DifferentiableAt ℂ g (p.cx a y) ∧
      t y = p.baseChange (p.f a) (p.f y) (g (p.cx a y))}

theorem totalSpan_res {U V : Opens X} (i : U ≤ V) :
    p.totalSpan V ≤ p.totalSpan U := by
  unfold totalSpan
  refine (AddSubgroup.closure_le _).2 ?_
  rintro t ⟨a,g,k,h⟩
  apply AddSubgroup.subset_closure
  exact ⟨a,g,k,fun y hy => h y (i hy)⟩

theorem pullSpan_res {U V : Opens X} (i : U ≤ V) :
    p.pullSpan V ≤ p.pullSpan U := by
  unfold pullSpan
  refine (AddSubgroup.closure_le _).2 ?_
  rintro t ⟨a,g,h⟩
  apply AddSubgroup.subset_closure
  exact ⟨a,g,fun y hy => h y (i hy)⟩

/-- The sheaves generated locally by the tangent and pullback frames. -/
def TX (x : X) : AddSubgroup (X → B × W) :=
  around p.totalSpan p.totalSpan_res x

def Q (x : X) : AddSubgroup (X → B) :=
  around p.pullSpan p.pullSpan_res x

/-- The relative tangent sheaf is the vertical kernel of df. -/
def F (x : X) : AddSubgroup (X → W) :=
  (p.TX x).comap (incl0 X B W)

theorem projectSpan (U : Opens X) :
    p.totalSpan U ≤ (p.pullSpan U).comap (pr0 X B W) := by
  unfold totalSpan
  refine (AddSubgroup.closure_le _).2 ?_
  rintro t ⟨a,g,k,h⟩
  change pr0 X B W t ∈ p.pullSpan U
  unfold pullSpan
  apply AddSubgroup.subset_closure
  refine ⟨a,g,?_⟩
  intro y hy
  obtain ⟨hm,hg,_,he⟩ := h y hy
  exact ⟨hm,hg,(congrArg Prod.fst he).trans
    (p.firstRow a y hm (g (p.cx a y),k (p.cx a y)))⟩

/-- In a product chart a section of Q lifts by adjoining zero as its
fiber coordinate. This proves local surjectivity of the tangent map. -/
theorem liftSpan (U : Opens X) :
    p.pullSpan U ≤ (p.totalSpan U).map (pr0 X B W) := by
  unfold pullSpan
  refine (AddSubgroup.closure_le _).2 ?_
  rintro v ⟨a,g,h⟩
  let t : X → B × W := fun y =>
    (v y,(p.totalChange a y (g (p.cx a y),0)).2)
  refine ⟨t,?_,rfl⟩
  unfold totalSpan
  apply AddSubgroup.subset_closure
  refine ⟨a,g,fun _ => 0,?_⟩
  intro y hy
  obtain ⟨hm,hg,he⟩ := h y hy
  refine ⟨hm,hg,?_,?_⟩
  · apply differentiableAt_const
  · exact Prod.ext (he.trans (p.firstRow a y hm (g (p.cx a y),0)).symm) rfl

theorem tangent_image (x : X) :
    (p.TX x).map (pr0 X B W) = p.Q x := by
  apply le_antisymm
  · rintro u ⟨t,⟨U,hU,ht⟩,rfl⟩
    exact ⟨U,hU,p.projectSpan U ht⟩
  · rintro u ⟨U,hU,hu⟩
    obtain ⟨t,ht,he⟩ := p.liftSpan U hu
    exact ⟨t,⟨U,hU,ht⟩,he⟩

theorem zero_regular {U : Opens X} {x : X} {t : X → B × W}
    (hx : x ∈ U) (h : ∀ y ∈ U, t y = 0) : t ∈ p.TX x := by
  let R : Opens X := ⟨(p.cx x).source,(p.cx x).open_source⟩
  refine ⟨U ⊓ R,⟨hx,p.memX x⟩,?_⟩
  unfold totalSpan
  apply AddSubgroup.subset_closure
  refine ⟨x,fun _ => 0,fun _ => 0,?_⟩
  intro y hy
  refine ⟨hy.2,?_,?_,?_⟩
  · apply differentiableAt_const
  · apply differentiableAt_const
  · exact (h y hy.1).trans (map_zero (p.totalChange x y)).symm

theorem pull_regular (V : Opens S) (v : ↥(sections p.TS V)) :
    (fun x => v.1 (p.f x)) ∈ sections p.Q (p.pre V) := by
  refine ⟨?_,fun x hx => v.2.2 (p.f x) hx⟩
  intro x hx
  obtain ⟨U,g,hs,hg⟩ := v.2.1 (p.f x) hx
  let R : Opens X := ⟨(p.cx x).source,(p.cx x).open_source⟩
  refine ⟨p.pre U ⊓ R,⟨hs,p.memX x⟩,?_⟩
  unfold pullSpan
  apply AddSubgroup.subset_closure
  refine ⟨x,fun z => g z.1,?_⟩
  intro y hy
  obtain ⟨_,hd,he⟩ := hg (p.f y) hy.1
  refine ⟨hy.2,?_,?_⟩
  · have hd' : DifferentiableAt ℂ g
        ((ContinuousLinearMap.fst ℂ B W) (p.cx x y)) := by
      change DifferentiableAt ℂ g (p.cx x y).1
      rw [p.adapt x y hy.2]
      exact hd
    exact hd'.comp (p.cx x y) (ContinuousLinearMap.fst ℂ B W).differentiableAt
  · change v.1 (p.f y) = p.baseChange (p.f x) (p.f y) (g (p.cx x y).1)
    rw [p.adapt x y hy.2]
    exact he

/-- The canonical pullback TS → f_*Q on V. -/
def pullback (V : Opens S) :
    ↥(sections p.TS V) →+ ↥(sections p.Q (p.pre V)) where
  toFun v := ⟨fun x => v.1 (p.f x),p.pull_regular V v⟩
  map_zero' := Subtype.ext rfl
  map_add' := by
    intro v w
    exact Subtype.ext rfl

/-- Inclusion on the first cokernel stalks of the resolutions. -/
def i1 (x : X) : ((X → W) ⧸ p.F x) →+ ((X → B × W) ⧸ p.TX x) :=
  QuotientAddGroup.map (p.F x) (p.TX x) (incl0 X B W) (by
    intro a ha
    exact ha)

theorem i1_injective (x : X) : Function.Injective (p.i1 x) := by
  intro a b
  refine Quotient.inductionOn a ?_
  intro v
  refine Quotient.inductionOn b ?_
  intro w h
  change residue p.TX (incl0 X B W v) x = residue p.TX (incl0 X B W w) x at h
  change residue p.F v x = residue p.F w x
  have e := (residue_eq p.TX x _ _).mp h
  apply (residue_eq p.F x v w).mpr
  change incl0 X B W (v - w) ∈ p.TX x
  rw [map_sub]
  exact e

/-- The tangent projection on the first cokernel stalks. -/
def proj1 (x : X) : ((X → B × W) ⧸ p.TX x) →+ ((X → B) ⧸ p.Q x) :=
  QuotientAddGroup.map (p.TX x) (p.Q x) (pr0 X B W) (by
    intro a ha
    change pr0 X B W a ∈ p.Q x
    rw [← p.tangent_image x]
    exact ⟨a,ha,rfl⟩)

theorem proj1_surjective (x : X) : Function.Surjective (p.proj1 x) := by
  intro z
  refine Quotient.inductionOn z ?_
  intro v
  exact ⟨residue p.TX (fun y => (v y,0)) x,rfl⟩

/-- Exactness in degree one. Subtracting a regular tangent lift leaves
a vertical family, whose class is the required preimage. -/
theorem proj1_exact (x : X) (z : (X → B × W) ⧸ p.TX x) :
    p.proj1 x z = 0 ↔ ∃ w : (X → W) ⧸ p.F x, p.i1 x w = z := by
  constructor
  · refine Quotient.inductionOn z ?_
    intro b hb
    change residue p.Q (pr0 X B W b) x = 0 at hb
    have hm : pr0 X B W b ∈ p.Q x :=
      (mkKer (p.Q x) (pr0 X B W b)).mp hb
    rw [← p.tangent_image x] at hm
    obtain ⟨t,ht,he⟩ := hm
    have hv : pr0 X B W (b - t) = 0 := by
      rw [map_sub,he,sub_self]
    obtain ⟨w,hw⟩ := (projectionKernel (b - t)).mp hv
    refine ⟨residue p.F w x,?_⟩
    change residue p.TX (incl0 X B W w) x = residue p.TX b x
    have h0 : residue p.TX t x = 0 := (mkKer (p.TX x) t).mpr ht
    rw [hw,map_sub]
    change residue p.TX b x - residue p.TX t x = residue p.TX b x
    rw [h0,sub_zero]
  · rintro ⟨w,rfl⟩
    refine Quotient.inductionOn w ?_
    intro a
    change residue p.Q 0 x = 0
    exact (mkKer (p.Q x) 0).mpr (p.Q x).zero_mem

/-- Two degree-zero lifts differ vertically. Their differentials differ
by the image of one vertical boundary on the whole open. -/
theorem vertical_change {U : Opens X} (b c : X → B × W)
    (h : ∀ x ∈ U, (b x).1 = (c x).1) :
    ∃ w : X → W, ∀ x ∈ U, residue p.TX b x - residue p.TX c x =
      p.i1 x (residue p.F w x) := by
  let w : X → W := fun y => (b y).2 - (c y).2
  refine ⟨w,?_⟩
  intro x hx
  change (residue p.TX b - residue p.TX c) x =
    residue p.TX (incl0 X B W w) x
  rw [← map_sub]
  apply (residue_eq p.TX x (b - c) (incl0 X B W w)).mpr
  apply p.zero_regular hx
  intro y hy
  change (b y - c y) - ((0 : B),(b y).2 - (c y).2) = 0
  exact sub_eq_zero.mpr (Prod.ext (sub_eq_zero.mpr (h y hy)) rfl)

/-- Subtract a local holomorphic lift from the discontinuous lift.
The differential of the holomorphic lift vanishes. -/
theorem local_differential {U : Opens X} {u : X → B}
    (hu : ∀ x ∈ U, u ∈ p.Q x) (b : X → B × W)
    (hb : ∀ x ∈ U, (b x).1 = u x) (x : X) (hx : x ∈ U) :
    ∃ N : Opens X, x ∈ N ∧ ∃ w : X → W,
      ∀ y ∈ N, residue p.TX b y = p.i1 y (residue p.F w y) := by
  have h : u ∈ (p.TX x).map (pr0 X B W) := by
    rw [p.tangent_image x]
    exact hu x hx
  obtain ⟨t,⟨N,hn,ht⟩,he⟩ := h
  have eq : ∀ y ∈ U, (b y).1 = (t y).1 := fun y hy =>
    (hb y hy).trans (congrFun he y).symm
  obtain ⟨w,hw⟩ := p.vertical_change b t eq
  refine ⟨U ⊓ N,⟨hx,hn⟩,w,?_⟩
  intro y hy
  have ht0 : residue p.TX t y = 0 :=
    (mkKer (p.TX y) t).mpr ⟨N,hy.2,ht⟩
  have e := hw y hy.1
  rw [ht0,sub_zero] at e
  exact e

/-- A pair of cochains, in degrees zero and one respectively. -/
abbrev LiftData := (X → B × W) × Cochains p.F

/-- The equations for lifting the section and taking its differential. -/
def Fits (U : Opens X) (u : X → B) (a : p.LiftData) : Prop :=
  (∀ x ∈ U, (a.1 x).1 = u x) ∧
  ∀ x ∈ U, p.i1 x (a.2 x) = residue p.TX a.1 x

/-- Degree zero splits on discontinuous sections by u ↦ (u,0).
Exactness in degree one supplies preimages of its differential. -/
theorem lift_exists {U : Opens X} (u : X → B) (hu : ∀ x ∈ U, u ∈ p.Q x) :
    ∃ a : p.LiftData, p.Fits U u a := by
  let b : X → B × W := fun x => (u x,0)
  have hb : ∀ x ∈ U, (b x).1 = u x := fun _ _ => rfl
  have h (x : ↥U) : ∃ z : (X → W) ⧸ p.F x.1,
      p.i1 x.1 z = residue p.TX b x.1 := by
    apply (p.proj1_exact x.1 (residue p.TX b x.1)).mp
    change residue p.Q u x.1 = 0
    exact (mkKer (p.Q x.1) u).mpr (hu x.1 x.2)
  obtain ⟨z,hz⟩ := extendValues U (fun x => (X → W) ⧸ p.F x)
    (fun x => Classical.choose (h x))
  refine ⟨(b,z),hb,?_⟩
  intro x hx
  exact (congrArg (p.i1 x) (hz ⟨x,hx⟩)).trans
    (Classical.choose_spec (h ⟨x,hx⟩))

theorem isCycle {U : Opens X} {u : X → B} {a : p.LiftData}
    (hu : ∀ x ∈ U, u ∈ p.Q x) (ha : p.Fits U u a) : a.2 ∈ Z1 p.F U := by
  intro x hx
  obtain ⟨N,hn,w,hw⟩ := p.local_differential hu a.1 ha.1 x hx
  refine ⟨U ⊓ N,⟨hx,hn⟩,w,?_⟩
  intro y hy
  exact p.i1_injective y ((ha.2 y hy.1).trans (hw y hy.2))

theorem changeLift {U : Opens X} {u : X → B} {a b : p.LiftData}
    (ha : p.Fits U u a) (hb : p.Fits U u b) : a.2 - b.2 ∈ B1 p.F U := by
  obtain ⟨w,hw⟩ := p.vertical_change (U := U) a.1 b.1
    (fun x hx => (ha.1 x hx).trans (hb.1 x hx).symm)
  refine ⟨w,?_⟩
  intro x hx
  apply p.i1_injective x
  change p.i1 x (a.2 x - b.2 x) = p.i1 x (residue p.F w x)
  rw [map_sub,ha.2 x hx,hb.2 x hx]
  exact hw x hx

theorem restrictFits {U V : Opens X} {u : X → B} {a : p.LiftData}
    (i : U ≤ V) (h : p.Fits V u a) : p.Fits U u a :=
  ⟨fun x hx => h.1 x (i hx),fun x hx => h.2 x (i hx)⟩

theorem addFits {U : Opens X} {u v : X → B} {a b : p.LiftData}
    (ha : p.Fits U u a) (hb : p.Fits U v b) : p.Fits U (u + v) (a + b) := by
  constructor
  · intro x hx
    change (a.1 x).1 + (b.1 x).1 = u x + v x
    rw [ha.1 x hx,hb.1 x hx]
  · intro x hx
    refine Eq.trans ?_ (congrFun (map_add (residue p.TX) a.1 b.1) x).symm
    change p.i1 x (a.2 x + b.2 x) = residue p.TX a.1 x + residue p.TX b.1 x
    rw [map_add,ha.2 x hx,hb.2 x hx]

/-- Degree-one cohomology of the restricted relative tangent sheaf. -/
abbrev H1 (U : Opens X) := (resolution p.F).H U

def openLift (U : Opens X) (u : ↥(sections p.Q U)) : p.LiftData :=
  Classical.choose (p.lift_exists (U := U) u.1 u.2.1)

theorem openLift_spec (U : Opens X) (u : ↥(sections p.Q U)) :
    p.Fits U u.1 (p.openLift U u) :=
  Classical.choose_spec (p.lift_exists (U := U) u.1 u.2.1)

def openClass (U : Opens X) (u : ↥(sections p.Q U)) : p.H1 U :=
  ((resolution p.F).obj U).cl (p.openLift U u).2
    (p.isCycle u.2.1 (p.openLift_spec U u))

theorem openClass_eq (U : Opens X) (u : ↥(sections p.Q U))
    (a : p.LiftData) (ha : p.Fits U u.1 a) :
    p.openClass U u = ((resolution p.F).obj U).cl a.2 (p.isCycle u.2.1 ha) :=
  sameClass ((resolution p.F).obj U) (p.openLift U u).2 a.2
    (p.isCycle u.2.1 (p.openLift_spec U u)) (p.isCycle u.2.1 ha)
    (p.changeLift (p.openLift_spec U u) ha)

/-- The cohomological connecting homomorphism on an open of X. -/
def delta (U : Opens X) : ↥(sections p.Q U) →+ p.H1 U where
  toFun := p.openClass U
  map_zero' := by
    have h : p.Fits U 0 0 := by
      refine ⟨fun _ _ => rfl,?_⟩
      intro x hx
      exact (map_zero (p.i1 x)).trans (congrFun (map_zero (residue p.TX)) x).symm
    exact (p.openClass_eq U 0 0 h).trans (classZero ((resolution p.F).obj U))
  map_add' := by
    intro u v
    have h := p.addFits (p.openLift_spec U u) (p.openLift_spec U v)
    refine (p.openClass_eq U (u + v) (p.openLift U u + p.openLift U v) h).trans ?_
    exact classAdd ((resolution p.F).obj U) (p.openLift U u).2 (p.openLift U v).2
      (p.isCycle u.2.1 (p.openLift_spec U u))
      (p.isCycle v.2.1 (p.openLift_spec U v))

theorem delta_res {U V : Opens X} (i : U ≤ V)
    (u : ↥(sections p.Q U)) (v : ↥(sections p.Q V))
    (he : ∀ x ∈ U, u.1 x = v.1 x) :
    (resolution p.F).res i (p.delta V v) = p.delta U u := by
  let a := p.openLift V v
  have ha : p.Fits V v.1 a := p.openLift_spec V v
  have hb : p.Fits U u.1 a :=
    ⟨fun x hx => (ha.1 x (i hx)).trans (he x hx).symm,
     fun x hx => ha.2 x (i hx)⟩
  exact (p.openClass_eq U u a hb).symm

/-- Applying f_* to the resolution evaluates its terms on preimages. -/
def pushed : Family S (Cochains p.F) where
  obj V := (resolution p.F).obj (p.pre V)
  rz := by
    intro U V i
    exact (resolution p.F).rz (p.pre_mono i)
  rb := by
    intro U V i
    exact (resolution p.F).rb (p.pre_mono i)

/-- Sections of the first cohomology sheaf of the pushed resolution. -/
abbrev R1Sections (V : Opens S) := ↥(cohomSections p.pushed V)

/-- The canonical map from cohomology on the inverse image to sections
of its associated sheaf on the base. -/
def etaF (V : Opens S) : p.H1 (p.pre V) →+ p.R1Sections V :=
  sheafUnit p.pushed V

/-- The lift and differential equations in the stalk of the directly
imaged complex may hold on any smaller base neighborhood. -/
def NearLift (V : Opens S) (u : ↥(sections p.Q (p.pre V)))
    (s : ↥V) (a : p.LiftData) : Prop :=
  ∃ U : Opens S, s.1 ∈ U ∧ U ≤ V ∧ p.Fits (p.pre U) u.1 a

theorem near_exists (V : Opens S) (u : ↥(sections p.Q (p.pre V))) (s : ↥V) :
    ∃ a : p.LiftData, p.NearLift V u s a := by
  obtain ⟨a,ha⟩ := p.lift_exists (U := p.pre V) u.1 u.2.1
  exact ⟨a,V,s.2,le_refl V,ha⟩

def nearData (V : Opens S) (u : ↥(sections p.Q (p.pre V))) (s : ↥V) :
    p.LiftData := Classical.choose (p.near_exists V u s)

theorem near_spec (V : Opens S) (u : ↥(sections p.Q (p.pre V))) (s : ↥V) :
    p.NearLift V u s (p.nearData V u s) :=
  Classical.choose_spec (p.near_exists V u s)

theorem nearCycle (V : Opens S) (u : ↥(sections p.Q (p.pre V)))
    (s : ↥V) (a : p.LiftData) (ha : p.NearLift V u s a) :
    a.2 ∈ (p.pushed.fiber s.1).Z := by
  obtain ⟨U,hs,i,h⟩ := ha
  refine ⟨U,hs,?_⟩
  exact p.isCycle (U := p.pre U) (u := u.1)
    (fun x hx => u.2.1 x (p.pre_mono i hx)) h

/-- The connecting map of the stalk complex of f_*I, calculated by
lifting in degree zero and taking the differential in degree one. -/
def boundaryValue (V : Opens S) (u : ↥(sections p.Q (p.pre V))) (s : ↥V) :
    (p.pushed.fiber s.1).H :=
  (p.pushed.fiber s.1).cl (p.nearData V u s).2
    (p.nearCycle V u s _ (p.near_spec V u s))

/-- Independence of both the representative neighborhood and the lift.
The difference is a boundary over the intersection of the neighborhoods. -/
theorem value_by_lift (V : Opens S) (u : ↥(sections p.Q (p.pre V)))
    (s : ↥V) (a : p.LiftData) (ha : p.NearLift V u s a) :
    p.boundaryValue V u s =
      (p.pushed.fiber s.1).cl a.2 (p.nearCycle V u s a ha) := by
  refine sameClass (p.pushed.fiber s.1) (p.nearData V u s).2 a.2
    (p.nearCycle V u s _ (p.near_spec V u s)) (p.nearCycle V u s a ha) ?_
  obtain ⟨U,hu,i,hb⟩ := p.near_spec V u s
  obtain ⟨W,hw,j,hc⟩ := ha
  have l : U ⊓ W ≤ U := inf_le_left
  have r : U ⊓ W ≤ W := inf_le_right
  exact ⟨U ⊓ W,⟨hu,hw⟩,p.changeLift
    (p.restrictFits (p.pre_mono l) hb) (p.restrictFits (p.pre_mono r) hc)⟩

/-- A lift on the entire inverse image is also a representative of
the germ lift at every base point. -/
theorem value_eq (V : Opens S) (u : ↥(sections p.Q (p.pre V))) (s : ↥V) :
    p.boundaryValue V u s =
      germMap p.pushed V s.1 s.2 (p.delta (p.pre V) u) :=
  p.value_by_lift V u s (p.openLift (p.pre V) u)
    ⟨V,s.2,le_refl V,p.openLift_spec (p.pre V) u⟩

/-- The direct-image connecting morphism. Its stalk values glue because
any representative lift supplies the same class at all nearby points. -/
def boundary (V : Opens S) :
    ↥(sections p.Q (p.pre V)) →+ p.R1Sections V where
  toFun u := ⟨p.boundaryValue V u, by
    intro s
    obtain ⟨U,hs,i,h⟩ := p.near_spec V u s
    have hz : (p.nearData V u s).2 ∈ (p.pushed.obj U).Z :=
      p.isCycle (U := p.pre U) (u := u.1)
        (fun x hx => u.2.1 x (p.pre_mono i hx)) h
    refine ⟨U,hs,(p.nearData V u s).2,hz,?_⟩
    intro t ht
    exact p.value_by_lift V u t (p.nearData V u s) ⟨U,ht,i,h⟩⟩
  map_zero' := by
    apply Subtype.ext
    funext s
    change p.boundaryValue V 0 s = 0
    simp only [p.value_eq, map_zero]
    exact map_zero (germMap p.pushed V s.1 s.2)
  map_add' := by
    intro u v
    apply Subtype.ext
    funext s
    change p.boundaryValue V (u + v) s = p.boundaryValue V u s + p.boundaryValue V v s
    simp only [p.value_eq, map_add]
    exact map_add (germMap p.pushed V s.1 s.2)
      (p.delta (p.pre V) u) (p.delta (p.pre V) v)

theorem boundary_res {U V : Opens S} (i : U ≤ V)
    (u : ↥(sections p.Q (p.pre U))) (v : ↥(sections p.Q (p.pre V)))
    (he : ∀ x ∈ p.pre U, u.1 x = v.1 x) (s : ↥U) :
    (p.boundary U u).1 s = (p.boundary V v).1 ⟨s.1,i s.2⟩ := by
  change p.boundaryValue U u s = p.boundaryValue V v ⟨s.1,i s.2⟩
  rw [p.value_eq, p.value_eq]
  have h : p.pushed.res i (p.delta (p.pre V) v) = p.delta (p.pre U) u :=
    p.delta_res (p.pre_mono i) u v he
  exact (congrArg (germMap p.pushed U s.1 s.2) h.symm).trans
    (germMap_res p.pushed i s.1 s.2 (p.delta (p.pre V) v))

/-- The Kodaira–Spencer morphism is the canonical pullback followed by
the direct-image connecting morphism. -/
def kodairaSpencer (V : Opens S) :
    ↥(sections p.TS V) →+ p.R1Sections V :=
  (p.boundary V).comp (p.pullback V)

end Fibration

/-- Local description in the proof of Lemma 3.6. The first equality
holds for every section of f*TS over X_V. Substitution of the pullback
of a holomorphic base vector field gives the second equality. -/
theorem localBoundary (p : Fibration X S B W) (V : Opens S) :
    (∀ u : ↥(sections p.Q (p.pre V)),
      p.boundary V u = p.etaF V (p.delta (p.pre V) u)) ∧
    (∀ v : ↥(sections p.TS V),
      p.kodairaSpencer V v = p.etaF V (p.delta (p.pre V) (p.pullback V v))) := by
  have h (u : ↥(sections p.Q (p.pre V))) :
      p.boundary V u = p.etaF V (p.delta (p.pre V) u) := by
    apply Subtype.ext
    funext s
    exact p.value_eq V u s
  exact ⟨h,fun v => h (p.pullback V v)⟩

end NzLean.HolomorphicConnections.DirectImageBoundaryOnOpenSets

end
