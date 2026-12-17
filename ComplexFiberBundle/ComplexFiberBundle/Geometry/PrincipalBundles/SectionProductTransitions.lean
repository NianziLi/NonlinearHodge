import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalHorizontalProducts
import ComplexFiberBundle.Geometry.AssociatedBundles.AdjointSheafAction
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

open Set Filter NonlinearHodge NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff
open NzLean.Arithmetic.AssociatedTau (SmoothPrincipal)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.DifferentialGeometry.SectionProductTransitions

/- Li–Sheng, arXiv:2602.13838v3, §2, Associated bundles, line 1009,
   proof of lem:b_rel_holo_associated. This is the product-coordinate
   step used in the proof of Lemma 2.31. We use the existing smooth
   principal bundle, construct the associated quotient, and compute its
   changes of coordinates. Complex smoothness expresses holomorphy.
   The underlying real models use restriction of scalars. -/

universe u

abbrev cModel (M : ComplexManifold.{u}) := 𝓘(ℂ,M.model)

abbrev rModel (M : ComplexManifold.{u}) :=
  letI : NormedSpace ℝ M.model := NormedSpace.restrictScalars ℝ ℂ M.model
  𝓘(ℝ,M.model)

abbrev rProd (M N : ComplexManifold.{u}) := (rModel M).prod (rModel N)

private theorem realAt (M N : ComplexManifold.{u})
    {U : Type*} {V : Type*}
    [TopologicalSpace U] [ChartedSpace M.model U]
    [TopologicalSpace V] [ChartedSpace N.model V]
    {f : U → V} {x : U}
    (h : ContMDiffAt (cModel M) (cModel N) ∞ f x) :
    ContMDiffAt (rModel M) (rModel N) ∞ f x := by
  letI : NormedSpace ℝ M.model := NormedSpace.restrictScalars ℝ ℂ M.model
  letI : NormedSpace ℝ N.model := NormedSpace.restrictScalars ℝ ℂ N.model
  letI : IsScalarTower ℝ ℂ M.model :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower ℝ ℂ N.model :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hh := contMDiffAt_iff.mp h
  exact contMDiffAt_iff.mpr ⟨hh.1, hh.2.restrict_scalars ℝ⟩

private theorem realBinary (M N K : ComplexManifold.{u})
    {f : M.carrier × N.carrier → K.carrier}
    (h : ContMDiff ((cModel M).prod (cModel N)) (cModel K) ∞ f) :
    ContMDiff (rProd M N) (rModel K) ∞ f := by
  letI : NormedSpace ℝ M.model := NormedSpace.restrictScalars ℝ ℂ M.model
  letI : NormedSpace ℝ N.model := NormedSpace.restrictScalars ℝ ℂ N.model
  letI : NormedSpace ℝ K.model := NormedSpace.restrictScalars ℝ ℂ K.model
  letI : IsScalarTower ℝ ℂ (M.model × N.model) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower ℝ ℂ K.model :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  intro x
  have hh := contMDiffAt_iff.mp (h x)
  exact contMDiffAt_iff.mpr ⟨hh.1, hh.2.restrict_scalars ℝ⟩

/-- The two holomorphic operations of the complex Lie group. -/
structure HolomorphicGroup (G : ComplexManifold.{u}) [Group G.carrier] : Prop where
  mul : ContMDiff ((cModel G).prod (cModel G)) (cModel G) ∞
    (fun z : G.carrier × G.carrier => z.1 * z.2)
  inv : ContMDiff (cModel G) (cModel G) ∞ (fun g : G.carrier => g⁻¹)

abbrev HolAction (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] : Prop :=
  ContMDiff ((cModel G).prod (cModel Y)) (cModel Y) ∞
    (fun z : G.carrier × Y.carrier => z.1 • z.2)

/-- An arbitrary complex coordinate chart, with both maps holomorphic
on their respective open domains. -/
structure HolChart (M : ComplexManifold.{u}) where
  e : OpenPartialHomeomorph M.carrier M.model
  hol : ∀ x ∈ e.source, ContMDiffAt (cModel M) (cModel M) ∞ e x
  holInv : ∀ z ∈ e.target, ContMDiffAt (cModel M) (cModel M) ∞ e.symm z

private theorem outPair (M N : ComplexManifold.{u})
    (a : HolChart M) (b : HolChart N) (x : M.carrier × N.carrier)
    (hx : x ∈ (a.e.prod b.e).source) :
    ContMDiffAt (rProd M N) (rProd M N) ∞ (a.e.prod b.e) x := by
  have hf : ContMDiffAt (rProd M N) (rModel M) ∞
      (@Prod.fst M.carrier N.carrier) x := contMDiff_fst x
  have hs : ContMDiffAt (rProd M N) (rModel N) ∞
      (@Prod.snd M.carrier N.carrier) x := contMDiff_snd x
  exact ((realAt M M (a.hol x.1 hx.1)).comp x hf).prodMk
    ((realAt N N (b.hol x.2 hx.2)).comp x hs)

private theorem inPair (M N : ComplexManifold.{u})
    (a : HolChart M) (b : HolChart N) (z : M.model × N.model)
    (hz : z ∈ (a.e.prod b.e).target) :
    ContMDiffAt (rProd M N) (rProd M N) ∞ (a.e.prod b.e).symm z := by
  have hf : ContMDiffAt (rProd M N) (rModel M) ∞
      (@Prod.fst M.model N.model) z := contMDiff_fst z
  have hs : ContMDiffAt (rProd M N) (rModel N) ∞
      (@Prod.snd M.model N.model) z := contMDiff_snd z
  exact ((realAt M M (a.holInv z.1 hz.1)).comp z hf).prodMk
    ((realAt N N (b.holInv z.2 hz.2)).comp z hs)

variable {S G : ComplexManifold.{u}} [Group G.carrier]
  {E P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P]

variable (D : SmoothPrincipal S G E P)

/-- A local section is represented by a function with arbitrary values
outside its open domain. All section conditions are confined to that domain. -/
structure LocalSection where
  dom : Set S.carrier
  open_dom : IsOpen dom
  sec : S.carrier → P
  over : ∀ s ∈ dom, D.projection (sec s) = s
  smooth : ∀ s ∈ dom, ContMDiffAt (rModel S) 𝓘(ℝ,E) ∞ sec s

private theorem inSource (t : S.carrier) (p : P)
    (h : D.projection p ∈ (D.triv t).baseSet) : p ∈ (D.triv t).source := by
  rw [(D.triv t).source_eq]
  exact h

private def labelRatio (t : S.carrier) (a p : P) : G.carrier :=
  (D.triv t a).2⁻¹ * (D.triv t p).2

/-- The group coordinate of p in the frame supplied by the section. -/
def groupCoordinate (i : LocalSection D) (p : P) : G.carrier :=
  labelRatio D (D.projection p) (i.sec (D.projection p)) p

private theorem coordRight (i : LocalSection D) (p : P) (g : G.carrier) :
    groupCoordinate D i (D.right p g) = groupCoordinate D i p * g := by
  have hp := inSource D (D.projection p) p (D.covers _)
  unfold groupCoordinate labelRatio
  rw [D.over, D.label (D.projection p) p hp, mul_assoc]

private theorem coordSelf (i : LocalSection D) (s : S.carrier) (hs : s ∈ i.dom) :
    groupCoordinate D i (i.sec s) = 1 := by
  unfold groupCoordinate labelRatio
  rw [i.over s hs, inv_mul_cancel]

private theorem rightCoord (i : LocalSection D) (p : P)
    (hp : D.projection p ∈ i.dom) :
    D.right (i.sec (D.projection p)) (groupCoordinate D i p) = p := by
  let t := D.projection p
  let a := i.sec (D.projection p)
  have ht : D.projection p ∈ (D.triv t).baseSet := D.covers _
  have ha : D.projection a = D.projection p := i.over _ hp
  have ham := inSource D t a (by rw [ha]; exact ht)
  have hpm := inSource D t p ht
  have hr := inSource D t (D.right a (labelRatio D t a p)) (by
    rw [D.over, ha]
    exact ht)
  have he : D.triv t (D.right a (labelRatio D t a p)) = D.triv t p := by
    apply Prod.ext
    · exact ((D.triv t).proj_toFun _ hr).trans
        ((D.over a (labelRatio D t a p)).trans
          (ha.trans ((D.triv t).proj_toFun _ hpm).symm))
    · rw [D.label t a ham]
      unfold labelRatio
      rw [← mul_assoc, mul_inv_cancel, one_mul]
  have he' := congrArg (D.triv t).toOpenPartialHomeomorph.symm he
  exact ((D.triv t).toOpenPartialHomeomorph.left_inv hr).symm.trans
    (he'.trans ((D.triv t).toOpenPartialHomeomorph.left_inv hpm))

/-- Any principal trivialization containing the base point computes the
same group coordinate. This permits a fixed chart in a neighborhood. -/
private theorem coordLocal (i : LocalSection D) (t : S.carrier) (p : P)
    (hp : D.projection p ∈ i.dom) (ht : D.projection p ∈ (D.triv t).baseSet) :
    groupCoordinate D i p = labelRatio D t (i.sec (D.projection p)) p := by
  have ha : D.projection (i.sec (D.projection p)) ∈ (D.triv t).baseSet := by
    rw [i.over _ hp]
    exact ht
  have he := D.label t _ (inSource D t _ ha) (groupCoordinate D i p)
  rw [rightCoord D i p hp] at he
  unfold labelRatio
  rw [he, ← mul_assoc, inv_mul_cancel, one_mul]

private theorem coordSmooth (L : HolomorphicGroup G) (i : LocalSection D)
    (p : P) (hp : D.projection p ∈ i.dom) :
    ContMDiffAt 𝓘(ℝ,E) (rModel G) ∞ (groupCoordinate D i) p := by
  let t := D.projection p
  have ht : D.projection p ∈ (D.triv t).baseSet := D.covers _
  have ha : D.projection (i.sec (D.projection p)) ∈ (D.triv t).baseSet := by
    rw [i.over _ hp]
    exact ht
  have hf : ∀ u : P, D.projection u ∈ (D.triv t).baseSet →
      ContMDiffAt 𝓘(ℝ,E) (rProd S G) ∞ (D.triv t) u :=
    fun u hu => D.forward t u (inSource D t u hu)
  have pr : ContMDiff (rProd S G) (rModel G) ∞
      (@Prod.snd S.carrier G.carrier) := contMDiff_snd
  have hleft : ContMDiffAt 𝓘(ℝ,E) (rModel G) ∞
      (fun u : P => (D.triv t (i.sec (D.projection u))).2) p :=
    (pr _).comp p ((hf _ ha).comp p ((i.smooth _ hp).comp p (D.smooth p)))
  have hright : ContMDiffAt 𝓘(ℝ,E) (rModel G) ∞
      (fun u : P => (D.triv t u).2) p := (pr _).comp p (hf p ht)
  have hi := (realAt G G (L.inv ((D.triv t (i.sec (D.projection p))).2))).comp p hleft
  have hloc : ContMDiffAt 𝓘(ℝ,E) (rModel G) ∞
      (fun u : P => labelRatio D t (i.sec (D.projection u)) u) p :=
    (realBinary G G G L.mul _).comp p (hi.prodMk hright)
  have he : ∀ᶠ s in 𝓝 (D.projection p), s ∈ i.dom ∩ (D.triv t).baseSet :=
    (i.open_dom.inter (D.triv t).open_baseSet).mem_nhds ⟨hp, ht⟩
  apply hloc.congr_of_eventuallyEq
  filter_upwards [(D.smooth p).continuousAt.eventually he] with u hu
  exact coordLocal D i t u hu.1 hu.2

def fromFrame (i : LocalSection D) (z : S.carrier × G.carrier) : P :=
  D.right (i.sec z.1) z.2

private theorem fromFrameSmooth (i : LocalSection D) (z : S.carrier × G.carrier)
    (hz : z.1 ∈ i.dom) :
    ContMDiffAt (rProd S G) 𝓘(ℝ,E) ∞ (fromFrame D i) z := by
  have hf : ContMDiffAt (rProd S G) (rModel S) ∞
      (@Prod.fst S.carrier G.carrier) z := contMDiff_fst z
  have hs : ContMDiffAt (rProd S G) (rModel G) ∞
      (@Prod.snd S.carrier G.carrier) z := contMDiff_snd z
  exact (D.rightSmooth (i.sec z.1, z.2)).comp z
    (((i.smooth z.1 hz).comp z hf).prodMk hs)

/-- The principal trivialization determined by the section. -/
def frameChart (L : HolomorphicGroup G) (i : LocalSection D) :
    OpenPartialHomeomorph P (S.carrier × G.carrier) where
  toFun := fun p => (D.projection p, groupCoordinate D i p)
  invFun := fromFrame D i
  source := D.projection ⁻¹' i.dom
  target := Prod.fst ⁻¹' i.dom
  map_source' := by
    intro p hp
    exact hp
  map_target' := by
    intro z hz
    change D.projection (D.right (i.sec z.1) z.2) ∈ i.dom
    rw [D.over, i.over z.1 hz]
    exact hz
  left_inv' := by
    intro p hp
    exact rightCoord D i p hp
  right_inv' := by
    intro z hz
    change (D.projection (D.right (i.sec z.1) z.2),
      groupCoordinate D i (D.right (i.sec z.1) z.2)) = z
    rw [D.over, i.over z.1 hz, coordRight, coordSelf D i z.1 hz, one_mul]
  open_source := i.open_dom.preimage D.smooth.continuous
  open_target := i.open_dom.preimage continuous_fst
  continuousOn_toFun := by
    intro p hp
    exact ((D.smooth p).prodMk (coordSmooth D L i p hp)).continuousAt.continuousWithinAt
  continuousOn_invFun := by
    intro z hz
    exact (fromFrameSmooth D i z hz).continuousAt.continuousWithinAt

/-- The order of the arguments is i,j, so this is the paper's g_{ji}. -/
def transitionElement (i j : LocalSection D) (s : S.carrier) : G.carrier :=
  groupCoordinate D j (i.sec s)

variable (Y : ComplexManifold.{u})

private theorem liftSectionSmooth (i : LocalSection D) (z : S.carrier × Y.carrier)
    (hz : z.1 ∈ i.dom) :
    ContMDiffAt (rProd S Y) ((𝓘(ℝ,E)).prod (rModel Y)) ∞
      (fun w : S.carrier × Y.carrier => (i.sec w.1, w.2)) z := by
  have hf : ContMDiffAt (rProd S Y) (rModel S) ∞
      (@Prod.fst S.carrier Y.carrier) z := contMDiff_fst z
  have hs : ContMDiffAt (rProd S Y) (rModel Y) ∞
      (@Prod.snd S.carrier Y.carrier) z := contMDiff_snd z
  exact ((i.smooth z.1 hz).comp z hf).prodMk hs

variable [MulAction G.carrier Y.carrier]

/-- The diagonal orbit relation is written in balanced form. -/
def orbits : Setoid (P × Y.carrier) where
  r a b := ∃ g : G.carrier, D.right a.1 g = b.1 ∧ a.2 = g • b.2
  iseqv := by
    constructor
    · intro a
      exact ⟨1, D.unit a.1, by rw [one_smul]⟩
    · intro a b h
      obtain ⟨g, hg, hy⟩ := h
      refine ⟨g⁻¹, ?_, ?_⟩
      · rw [← hg, D.assoc, mul_inv_cancel, D.unit]
      · rw [hy, ← mul_smul, inv_mul_cancel, one_smul]
    · intro a b c hab hbc
      obtain ⟨g, hg, hy⟩ := hab
      obtain ⟨k, hk, hz⟩ := hbc
      refine ⟨g * k, ?_, ?_⟩
      · rw [← D.assoc, hg, hk]
      · rw [hy, hz, mul_smul]

abbrev Associated := Quotient (orbits D Y)

def q : P × Y.carrier → Associated D Y := Quotient.mk (orbits D Y)

private theorem balanced (p : P) (g : G.carrier) (y : Y.carrier) :
    q D Y (D.right p g, y) = q D Y (p, g • y) := by
  symm
  change Quotient.mk (orbits D Y) (p, g • y) =
    Quotient.mk (orbits D Y) (D.right p g, y)
  apply Quotient.sound
  exact ⟨g, rfl, rfl⟩

def bundleBase : Associated D Y → S.carrier :=
  Quotient.lift (fun a : P × Y.carrier => D.projection a.1) (by
    intro a b h
    change ∃ g : G.carrier, D.right a.1 g = b.1 ∧ a.2 = g • b.2 at h
    obtain ⟨g, hg, _⟩ := h
    rw [← hg, D.over])

/-- Descent of (p,y) ↦ (π(p),g_i(p) • y) to the actual quotient. -/
def chi (i : LocalSection D) : Associated D Y → S.carrier × Y.carrier :=
  Quotient.lift (fun a : P × Y.carrier =>
    (D.projection a.1, groupCoordinate D i a.1 • a.2)) (by
      intro a b h
      change ∃ g : G.carrier, D.right a.1 g = b.1 ∧ a.2 = g • b.2 at h
      obtain ⟨g, hg, hy⟩ := h
      rw [← hg, D.over, coordRight, hy, mul_smul])

def sectionPoint (i : LocalSection D) (z : S.carrier × Y.carrier) : Associated D Y :=
  q D Y (i.sec z.1, z.2)

private theorem fixedHol (A : HolAction G Y) (g : G.carrier) :
    ContMDiff (cModel Y) (cModel Y) ∞ (fun y : Y.carrier => g • y) := by
  intro y
  have hc : ContMDiffAt (cModel Y) (cModel G) ∞ (fun _ : Y.carrier => g) y :=
    contMDiffAt_const
  have hi : ContMDiffAt (cModel Y) (cModel Y) ∞ (fun w : Y.carrier => w) y :=
    contMDiffAt_id
  exact (A (g, y)).comp y (hc.prodMk hi)

private theorem qCont : Continuous (q D Y) :=
  continuous_def.mpr fun _ h => h

private theorem baseCont : Continuous (bundleBase D Y) := by
  refine continuous_def.mpr ?_
  intro U hU
  change IsOpen ((D.projection ∘ (@Prod.fst P Y.carrier)) ⁻¹' U)
  exact hU.preimage (D.smooth.continuous.comp continuous_fst)

private theorem qSmooth (L : HolomorphicGroup G) (A : HolAction G Y)
    (i : LocalSection D) (z : P × Y.carrier) (hz : D.projection z.1 ∈ i.dom) :
    ContMDiffAt ((𝓘(ℝ,E)).prod (rModel Y)) (rProd S Y) ∞
      (chi D Y i ∘ q D Y) z := by
  have hf : ContMDiffAt ((𝓘(ℝ,E)).prod (rModel Y)) 𝓘(ℝ,E) ∞
      (@Prod.fst P Y.carrier) z := contMDiff_fst z
  have hs : ContMDiffAt ((𝓘(ℝ,E)).prod (rModel Y)) (rModel Y) ∞
      (@Prod.snd P Y.carrier) z := contMDiff_snd z
  have hc := (coordSmooth D L i z.1 hz).comp z hf
  have hy := (realBinary G Y Y A (groupCoordinate D i z.1, z.2)).comp z
    (hc.prodMk hs)
  exact ((D.smooth z.1).comp z hf).prodMk hy

/-- In the quotient topology, openness is tested on the inverse image
under q. This descends the local continuity obtained from qSmooth. -/
private theorem chiCont (L : HolomorphicGroup G) (A : HolAction G Y)
    (i : LocalSection D) : ContinuousOn (chi D Y i) (bundleBase D Y ⁻¹' i.dom) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt, tendsto_def]
  intro V hV
  obtain ⟨W, hWV, hW, hxW⟩ := mem_nhds_iff.mp hV
  let U := (bundleBase D Y ⁻¹' i.dom) ∩ (chi D Y i ⁻¹' W)
  have hu : IsOpen U := by
    change IsOpen (q D Y ⁻¹' U)
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hd : IsOpen (q D Y ⁻¹' (bundleBase D Y ⁻¹' i.dom)) :=
      (i.open_dom.preimage (baseCont D Y)).preimage (qCont D Y)
    have he : ∀ᶠ w in 𝓝 z, q D Y w ∈ bundleBase D Y ⁻¹' i.dom :=
      hd.mem_nhds hz.1
    have hw : ∀ᶠ w in 𝓝 ((chi D Y i ∘ q D Y) z), w ∈ W :=
      hW.mem_nhds hz.2
    exact he.and ((qSmooth D Y L A i z hz.1).continuousAt.eventually hw)
  exact mem_of_superset (hu.mem_nhds ⟨hx, hxW⟩) (fun _ hy => hWV hy.2)

/-- The product chart on the associated bundle. Its source is exactly
f⁻¹(U_i), and its inverse sends (s,y) to [σ_i(s),y]. -/
def productChart (L : HolomorphicGroup G) (A : HolAction G Y) (i : LocalSection D) :
    OpenPartialHomeomorph (Associated D Y) (S.carrier × Y.carrier) where
  toFun := chi D Y i
  invFun := sectionPoint D Y i
  source := bundleBase D Y ⁻¹' i.dom
  target := Prod.fst ⁻¹' i.dom
  map_source' := by
    intro x hx
    induction x using Quotient.inductionOn with
    | _ z => exact hx
  map_target' := by
    intro z hz
    change D.projection (i.sec z.1) ∈ i.dom
    rw [i.over z.1 hz]
    exact hz
  left_inv' := by
    intro x hx
    induction x using Quotient.inductionOn with
    | _ z =>
      change D.projection z.1 ∈ i.dom at hx
      change q D Y (i.sec (D.projection z.1), groupCoordinate D i z.1 • z.2) = q D Y z
      rw [← balanced D Y, rightCoord D i z.1 hx]
  right_inv' := by
    intro z hz
    change (D.projection (i.sec z.1), groupCoordinate D i (i.sec z.1) • z.2) = z
    rw [i.over z.1 hz, coordSelf D i z.1 hz, one_smul]
  open_source := i.open_dom.preimage (baseCont D Y)
  open_target := i.open_dom.preimage continuous_fst
  continuousOn_toFun := chiCont D Y L A i
  continuousOn_invFun := by
    intro z hz
    exact ((qCont D Y).continuousAt.comp
      (liftSectionSmooth D Y i z hz).continuousAt).continuousWithinAt

/-- Composition with independently chosen complex base and fiber charts. -/
def adapted (L : HolomorphicGroup G) (A : HolAction G Y) (i : LocalSection D)
    (a : HolChart S) (c : HolChart Y) :
    OpenPartialHomeomorph (Associated D Y) (S.model × Y.model) :=
  (productChart D Y L A i).trans (a.e.prod c.e)

def overlapChange (L : HolomorphicGroup G) (A : HolAction G Y)
    (i j : LocalSection D) (a b : HolChart S) (c d : HolChart Y) :
    OpenPartialHomeomorph (S.model × Y.model) (S.model × Y.model) :=
  (adapted D Y L A i a c).symm.trans (adapted D Y L A j b d)

def localQuotient (L : HolomorphicGroup G) (A : HolAction G Y)
    (i : LocalSection D) (z : (S.carrier × G.carrier) × Y.carrier) :
    S.carrier × Y.carrier :=
  productChart D Y L A i (q D Y ((frameChart D L i).symm z.1, z.2))

/-- The principal frame is smooth in both directions. The associated
chart has the stated section formula, and the quotient is smooth both
before and after applying the complex coordinate charts. -/
def SectionFacts (L : HolomorphicGroup G) (A : HolAction G Y)
    (i : LocalSection D) : Prop :=
  (∀ p : P, D.projection p ∈ i.dom →
    D.right (i.sec (D.projection p)) (groupCoordinate D i p) = p ∧
    ContMDiffAt 𝓘(ℝ,E) (rProd S G) ∞ (frameChart D L i) p) ∧
  (∀ z : S.carrier × G.carrier, z.1 ∈ i.dom →
    ContMDiffAt (rProd S G) 𝓘(ℝ,E) ∞ (frameChart D L i).symm z) ∧
  (∀ s ∈ i.dom, ∀ y : Y.carrier,
    productChart D Y L A i (q D Y (i.sec s, y)) = (s, y)) ∧
  (∀ z : P × Y.carrier, D.projection z.1 ∈ i.dom →
    productChart D Y L A i (q D Y z) =
      (D.projection z.1, groupCoordinate D i z.1 • z.2) ∧
    ContMDiffAt ((𝓘(ℝ,E)).prod (rModel Y)) (rProd S Y) ∞
      (productChart D Y L A i ∘ q D Y) z) ∧
  (∀ z : (S.carrier × G.carrier) × Y.carrier, z.1.1 ∈ i.dom →
    localQuotient D Y L A i z = (z.1.1, z.1.2 • z.2) ∧
    ContMDiffAt ((rProd S G).prod (rModel Y)) (rProd S Y) ∞
      (localQuotient D Y L A i) z) ∧
  (∀ (a : HolChart S) (c : HolChart Y) (z : P × Y.carrier),
    q D Y z ∈ (adapted D Y L A i a c).source →
    ContMDiffAt ((𝓘(ℝ,E)).prod (rModel Y)) (rProd S Y) ∞
      (adapted D Y L A i a c ∘ q D Y) z)

private theorem sectionFacts (L : HolomorphicGroup G) (A : HolAction G Y)
    (i : LocalSection D) : SectionFacts D Y L A i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨rightCoord D i p hp, (D.smooth p).prodMk (coordSmooth D L i p hp)⟩
  · intro z hz
    exact fromFrameSmooth D i z hz
  · intro s hs y
    exact (productChart D Y L A i).right_inv
      (show (s, y) ∈ (productChart D Y L A i).target from hs)
  · intro z hz
    exact ⟨rfl, qSmooth D Y L A i z hz⟩
  · intro z hz
    constructor
    · change productChart D Y L A i
        (q D Y (D.right (i.sec z.1.1) z.1.2, z.2)) = _
      rw [balanced D Y]
      exact (productChart D Y L A i).right_inv
        (show (z.1.1, z.1.2 • z.2) ∈ (productChart D Y L A i).target from hz)
    · have hf : ContMDiffAt ((rProd S G).prod (rModel Y)) (rProd S G) ∞
          (@Prod.fst (S.carrier × G.carrier) Y.carrier) z := contMDiff_fst z
      have hs : ContMDiffAt ((rProd S G).prod (rModel Y)) (rModel Y) ∞
          (@Prod.snd (S.carrier × G.carrier) Y.carrier) z := contMDiff_snd z
      have he : D.projection (fromFrame D i z.1) ∈ i.dom := by
        unfold fromFrame
        rw [D.over, i.over z.1.1 hz]
        exact hz
      have hpre : ContMDiffAt ((rProd S G).prod (rModel Y))
          ((𝓘(ℝ,E)).prod (rModel Y)) ∞
          (fun x : (S.carrier × G.carrier) × Y.carrier =>
            (fromFrame D i x.1, x.2)) z :=
        ((fromFrameSmooth D i z.1 hz).comp z hf).prodMk hs
      change ContMDiffAt ((rProd S G).prod (rModel Y)) (rProd S Y) ∞
        ((chi D Y i ∘ q D Y) ∘
          (fun x : (S.carrier × G.carrier) × Y.carrier =>
            (fromFrame D i x.1, x.2))) z
      exact (qSmooth D Y L A i (fromFrame D i z.1, z.2) he).comp z hpre
  · intro a c z hz
    have he : (chi D Y i ∘ q D Y) z ∈ (a.e.prod c.e).source := hz.2
    exact (outPair S Y a c _ he).comp z (qSmooth D Y L A i z hz.1)

private theorem rawSmooth (L : HolomorphicGroup G) (A : HolAction G Y)
    (i j : LocalSection D) (w : S.carrier × Y.carrier)
    (hi : w.1 ∈ i.dom) (hj : D.projection (i.sec w.1) ∈ j.dom) :
    ContMDiffAt (rProd S Y) (rProd S Y) ∞ (chi D Y j ∘ sectionPoint D Y i) w := by
  change ContMDiffAt (rProd S Y) (rProd S Y) ∞
    ((chi D Y j ∘ q D Y) ∘
      (fun x : S.carrier × Y.carrier => (i.sec x.1, x.2))) w
  exact (qSmooth D Y L A j (i.sec w.1, w.2) hj).comp w
    (liftSectionSmooth D Y i w hi)

/-- The transition element is the group coordinate of σ_i in the j-frame.
Its defining equation determines it uniquely on the overlap. -/
def TransitionFacts (L : HolomorphicGroup G) (A : HolAction G Y)
    (i j : LocalSection D) : Prop :=
  IsOpen (i.dom ∩ j.dom) ∧
  ∀ s ∈ i.dom ∩ j.dom,
    transitionElement D i j s = (frameChart D L j (i.sec s)).2 ∧
    D.right (j.sec s) (transitionElement D i j s) = i.sec s ∧
    (∀ g : G.carrier, D.right (j.sec s) g = i.sec s → g = transitionElement D i j s) ∧
    transitionElement D j i s = (transitionElement D i j s)⁻¹ ∧
    ContMDiffAt (rModel S) (rModel G) ∞ (transitionElement D i j) s ∧
    ContMDiff (cModel Y) (cModel Y) ∞
      (fun y : Y.carrier => transitionElement D i j s • y) ∧
    ∀ y : Y.carrier,
      productChart D Y L A j ((productChart D Y L A i).symm (s, y)) =
        (s, transitionElement D i j s • y) ∧
      ContMDiffAt (rProd S Y) (rProd S Y) ∞
        (productChart D Y L A j ∘ (productChart D Y L A i).symm) (s, y)

private theorem transitionFacts (L : HolomorphicGroup G) (A : HolAction G Y)
    (i j : LocalSection D) : TransitionFacts D Y L A i j := by
  refine ⟨i.open_dom.inter j.open_dom, ?_⟩
  intro s hs
  have hj : D.projection (i.sec s) ∈ j.dom := by
    rw [i.over s hs.1]
    exact hs.2
  have he := rightCoord D j (i.sec s) hj
  rw [i.over s hs.1] at he
  refine ⟨rfl, he, ?_, ?_, ?_, fixedHol Y A (transitionElement D i j s), ?_⟩
  · intro g hg
    have hc := coordRight D j (j.sec s) g
    rw [hg, coordSelf D j s hs.2, one_mul] at hc
    exact hc.symm
  · unfold transitionElement groupCoordinate labelRatio
    rw [j.over s hs.2, i.over s hs.1, mul_inv_rev, inv_inv]
  · exact (coordSmooth D L j (i.sec s) hj).comp s (i.smooth s hs.1)
  · intro y
    refine ⟨?_, rawSmooth D Y L A i j (s, y) hs.1 hj⟩
    change (D.projection (i.sec s), transitionElement D i j s • y) =
      (s, transitionElement D i j s • y)
    rw [i.over s hs.1]

/-- The domain records both input chart targets, both section domains,
the output base chart source and the output fiber chart source. The
last derivative is taken only in the complex fiber variable. -/
def ChartFacts (i j : LocalSection D) (a b : HolChart S) (c d : HolChart Y)
    (T : OpenPartialHomeomorph (S.model × Y.model) (S.model × Y.model)) : Prop :=
  T.source = {z : S.model × Y.model |
    ((z.1 ∈ a.e.target ∧ z.2 ∈ c.e.target) ∧ a.e.symm z.1 ∈ i.dom) ∧
    a.e.symm z.1 ∈ j.dom ∧ a.e.symm z.1 ∈ b.e.source ∧
    transitionElement D i j (a.e.symm z.1) • c.e.symm z.2 ∈ d.e.source} ∧
  IsOpen T.source ∧
  (∀ t : S.model, IsOpen {v : Y.model | (t, v) ∈ T.source}) ∧
  ∀ z ∈ T.source,
    T z = (b.e (a.e.symm z.1),
      d.e (transitionElement D i j (a.e.symm z.1) • c.e.symm z.2)) ∧
    ContMDiffAt (rProd S Y) (rProd S Y) ∞ T z ∧
    ContMDiffAt (cModel Y) (cModel Y) ∞
      (fun v : Y.model => (T (z.1, v)).2) z.2

private theorem chartFacts (L : HolomorphicGroup G) (A : HolAction G Y)
    (i j : LocalSection D) (a b : HolChart S) (c d : HolChart Y) :
    ChartFacts D Y i j a b c d (overlapChange D Y L A i j a b c d) := by
  let T := overlapChange D Y L A i j a b c d
  refine ⟨?_, T.open_source, ?_, ?_⟩
  · apply Set.ext
    intro z
    change (((z.1 ∈ a.e.target ∧ z.2 ∈ c.e.target) ∧ a.e.symm z.1 ∈ i.dom) ∧
      D.projection (i.sec (a.e.symm z.1)) ∈ j.dom ∧
      D.projection (i.sec (a.e.symm z.1)) ∈ b.e.source ∧
      transitionElement D i j (a.e.symm z.1) • c.e.symm z.2 ∈ d.e.source) ↔ _
    constructor
    · intro hz
      have he := i.over (a.e.symm z.1) hz.1.2
      rw [he] at hz
      exact hz
    · intro hz
      have he := i.over (a.e.symm z.1) hz.1.2
      rw [he]
      exact hz
  · intro t
    change IsOpen ((fun v : Y.model => (t, v)) ⁻¹' T.source)
    exact T.open_source.preimage (continuous_const.prodMk continuous_id)
  · intro z hz
    let w := (a.e.prod c.e).symm z
    have hin : z ∈ (a.e.prod c.e).target := hz.1.1
    have hi : w.1 ∈ i.dom := hz.1.2
    have hj : D.projection (i.sec w.1) ∈ j.dom := hz.2.1
    have hout : (chi D Y j ∘ sectionPoint D Y i) w ∈ (b.e.prod d.e).source :=
      hz.2.2
    refine ⟨?_, ?_, ?_⟩
    · change (b.e (D.projection (i.sec w.1)),
        d.e (transitionElement D i j w.1 • w.2)) =
        (b.e w.1, d.e (transitionElement D i j w.1 • w.2))
      rw [i.over w.1 hi]
    · have hmid := (rawSmooth D Y L A i j w hi hj).comp z (inPair S Y a c z hin)
      change ContMDiffAt (rProd S Y) (rProd S Y) ∞
        ((b.e.prod d.e) ∘
          ((chi D Y j ∘ sectionPoint D Y i) ∘ (a.e.prod c.e).symm)) z
      exact (outPair S Y b d _ hout).comp z hmid
    · have hv : transitionElement D i j w.1 • c.e.symm z.2 ∈ d.e.source := hout.2
      have hmid := (fixedHol Y A (transitionElement D i j w.1) (c.e.symm z.2)).comp
        z.2 (c.holInv z.2 hin.2)
      change ContMDiffAt (cModel Y) (cModel Y) ∞
        (d.e ∘ ((fun y : Y.carrier => transitionElement D i j w.1 • y) ∘ c.e.symm)) z.2
      exact (d.hol _ hv).comp z.2 hmid

/-- Smooth fiberwise biholomorphic transitions between section product
charts. The two directions use the actual mutually inverse partial
homeomorphisms. The reverse group element is the inverse of the forward
one by TransitionFacts. SectionFacts also gives the local expression
(s,g,y) ↦ (s,g • y) and smoothness of the quotient map. -/
theorem smoothFiberwiseBiholomorphicTransitions
    (L : HolomorphicGroup G) (A : HolAction G Y) (i j : LocalSection D) :
    (∀ (p : P) (g : G.carrier) (y : Y.carrier),
      q D Y (D.right p g, y) = q D Y (p, g • y)) ∧
    SectionFacts D Y L A i ∧ SectionFacts D Y L A j ∧
    TransitionFacts D Y L A i j ∧ TransitionFacts D Y L A j i ∧
    ∀ (a b : HolChart S) (c d : HolChart Y),
      let T := overlapChange D Y L A i j a b c d
      ChartFacts D Y i j a b c d T ∧ ChartFacts D Y j i b a d c T.symm := by
  refine ⟨balanced D Y, sectionFacts D Y L A i, sectionFacts D Y L A j,
    transitionFacts D Y L A i j, transitionFacts D Y L A j i, ?_⟩
  intro a b c d
  exact ⟨chartFacts D Y L A i j a b c d, chartFacts D Y L A j i b a d c⟩

end NzLean.DifferentialGeometry.SectionProductTransitions

end