import ComplexFiberBundle.Geometry.PeriodMaps.FiberChernWitness
import Mathlib.Tactic.LinearCombination

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable (D : Type) [NormedAddCommGroup D] [NormedSpace ℂ D]
  {X : Type} [TopologicalSpace X] [ChartedSpace D X]
  {S : Type} [TopologicalSpace S] {f : X → S} {U : Opens X}


/-- On a fiberwise product neighborhood, R is the retraction to the central fiber.
Only its action as a filter map at points of that fiber is needed. -/
def retractsNear (K : Set X) (R : X → X) : Prop :=
  ∀ x ∈ K, R x = x ∧ Tendsto R (𝓝 x) (𝓝[K] x)

theorem uval_sub (z w : UnitValue) : uval (z - w) = uval z / uval w := by
  apply (eq_div_iff (uval_ne w)).mpr
  rw [← uval_add,sub_add_cancel]

/-- A continuous branch on a closed set extends as a holomorphic branch
near that set. Normalizing the quotient at one avoids a global branch cut. -/
def extendBranch (R : X → X) (w : X → UnitValue) (l : X → ℂ) (y : X) : ℂ :=
  l (R y) + ulog (w y - expUnit (l (R y)))

omit [TopologicalSpace X] in
theorem extendBranch_exp (R : X → X) (w : X → UnitValue) (l : X → ℂ) :
    expFun (extendBranch R w l) = w := by
  funext y
  change expUnit (l (R y) + ulog (w y - expUnit (l (R y)))) = w y
  rw [map_add,exp_ulog,add_sub_cancel]

omit [TopologicalSpace X] in
theorem extendBranch_eq {R : X → X} {w : X → UnitValue} {l : X → ℂ} {x : X}
    (hR : R x = x) (he : expUnit (l x) = w x) : extendBranch R w l x = l x := by
  simp [extendBranch,hR,he,ulog]

theorem extendBranch_analytic {K : Set X} {R : X → X} {w : X → UnitValue} {l : X → ℂ}
    {x : X} (hR : retractsNear K R) (hx : x ∈ K)
    (hl : ContinuousWithinAt l K x) (he : expUnit (l x) = w x)
    (hw : w ∈ unitCoeff D X x) : extendBranch R w l ∈ oxCoeff D X x := by
  apply continuous_log_analytic D
  · have hr : ContinuousAt (l ∘ R) x := by
      show Tendsto (l ∘ R) (𝓝 x) (𝓝 (l (R x)))
      rw [(hR x hx).1]
      exact Tendsto.comp hl (hR x hx).2
    have hu := (unitCoeff_iff D x w).mp hw
    change ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ (uval ∘ w) z at hu
    have hm : ContinuousAt (fun z => uval (w z - expUnit (l (R z)))) x := by
      simp only [uval_sub, uval_exp]
      exact hu.self_of_nhds.continuousAt.div ((hr.mul continuousAt_const).cexp)
        (Complex.exp_ne_zero _)
    have hs : uval (w x - expUnit (l (R x))) ∈ Complex.slitPlane := by
      rw [(hR x hx).1,he,sub_self,uval_zero]
      exact Complex.one_mem_slitPlane
    exact hr.add ((hm.clog hs).div_const tau)
  · rw [extendBranch_exp]
    exact hw

lemma branch_cocycle_near {x : X} {u v w : X → ℂ} (hu : u ∈ oxCoeff D X x)
    (hv : v ∈ oxCoeff D X x) (hw : w ∈ oxCoeff D X x)
    (he : expFun u + expFun v = expFun w)
    (hc : u x + v x = w x) : ∀ᶠ y in 𝓝 x, u y + v y = w y := by
  have ht : expFun (u+v-w) = 0 := by rw [map_sub,map_add,he,sub_self]
  choose n hn using fun y : X =>
    (expUnit_eq_zero_iff ((u+v-w) y)).mp (congrFun ht y)
  have hi : (fun y => (n y : ℂ)) ∈ oxCoeff D X x := by
    rw [← show (u+v-w) = (fun y => (n y : ℂ)) from funext hn]
    exact (oxCoeff D X x).sub_mem ((oxCoeff D X x).add_mem hu hv) hw
  filter_upwards [int_ox_const D n hi] with y hy
  apply sub_eq_zero.mp
  change (u+v-w) y = 0
  rw [hn y,hy,← hn x]
  exact sub_eq_zero.mpr hc

/-- A compact set has a finite closed shrinking of a given neighborhood cover. -/
theorem compact_closed_patches [RegularSpace X] {K : Set X}
    (hk : IsCompact K) {I : Type} (W : I → Opens X) (hW : ∀ x ∈ K, ∃ i, x ∈ W i) :
    ∃ (J : Type) (_ : Finite J) (r : J → I) (A : J → Set X),
      (∀ j, IsClosed (A j) ∧ A j ⊆ W (r j)) ∧
      (∀ x ∈ K, ∃ j, x ∈ interior (A j)) := by
  classical
  have h (x : ↥K) : ∃ (i : I) (A : Set X), IsClosed A ∧ A ⊆ W i ∧ x.val ∈ interior A := by
    obtain ⟨i,hi⟩ := hW x x.property
    obtain ⟨A,ha,hc,hw⟩ := exists_mem_nhds_isClosed_subset ((W i).isOpen.mem_nhds hi)
    exact ⟨i,A,hc,hw,mem_interior_iff_mem_nhds.mpr ha⟩
  choose i A hA hi ha using h
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover (fun x => interior (A x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,ha _⟩)
  refine ⟨↥t,inferInstance,fun j => i j.val,fun j => A j.val,
    fun j => ⟨hA _,hi _⟩,?_⟩
  intro x hx
  obtain ⟨a,hat,ha'⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨⟨a,hat⟩,ha'⟩

/-- A family of logarithms which obey the cocycle equation on an open
cover yields an actual H¹(O) preimage of the line bundle class. -/
theorem glueBranches {V : Opens X} (iVU : V ≤ U)
    (p : Code (unitCoeff D X) U)
    {I : Type} (W : I → Opens X) (b : I → X → UnitValue)
    (d : I → I → X → ℂ)
    (hc : ∀ x ∈ V, ∃ i, x ∈ W i)
    (hp : ∀ i x, x ∈ W i → p.rep x - b i ∈ unitCoeff D X x)
    (he : ∀ i j, expFun (d i j) = b i - b j)
    (ha : ∀ x ∈ V, ∀ i j, x ∈ W i → x ∈ W j → d i j ∈ oxCoeff D X x)
    (ht : ∀ x ∈ V, ∀ i j k, x ∈ W i → x ∈ W j → x ∈ W k →
      d i j x + d j k x = d i k x) :
    ∃ a : Code (oxCoeff D X) V, clQ ((expCoeff D X).mapCode a) = clQ (trim iVU p) := by
  classical
  by_cases hi : Nonempty I
  · let _ := hi
    choose! j hj using hc
    let u (i : I) (x : X) := d i (j x) x
    have hd (x : X) (hx : x ∈ V) (i k : I) (hi : x ∈ W i) (hk : x ∈ W k) :
        u i - u k ∈ oxCoeff D X x := by
      apply ox_germ_congr D (ha x hx i k hi hk)
      filter_upwards [V.isOpen.eventually_mem hx,(W i).isOpen.eventually_mem hi,
        (W k).isOpen.eventually_mem hk] with y hy yi yk
      exact sub_eq_iff_eq_add.mpr (ht y hy i k (j y) yi yk (hj y hy)).symm
    let a : Code (oxCoeff D X) V :=
      { rep := fun x => u (j x)
        lift := by
          intro x hx
          refine ⟨u (j x),?_⟩
          filter_upwards [V.isOpen.eventually_mem hx,(W (j x)).isOpen.eventually_mem
            (hj x hx)] with y hy hy'
          exact hd y hy _ _ (hj y hy) hy' }
    refine ⟨a,Quot.sound ⟨fun x => b (j x) x,?_⟩⟩
    intro x hx
    have hen : expFun (u (j x)) = b (j x) - (fun y => b (j y) y) :=
      funext fun y => congrFun (he (j x) (j y)) y
    change p.rep x - expFun (u (j x)) - (fun y => b (j y) y) ∈ unitCoeff D X x
    rw [hen,show p.rep x - (b (j x) - (fun y => b (j y) y)) - (fun y => b (j y) y) =
      p.rep x - b (j x) by abel]
    exact hp (j x) x (hj x hx)
  · exact ⟨unrestricted _ _ 0,Quot.sound ⟨0,fun x hx =>
      (hi ⟨(hc x hx).choose⟩).elim⟩⟩

/-- Fiberwise Chern vanishing entails an additive holomorphic lift on a
neighborhood of the fiber. No degree assumption on neighboring fibers is used. -/
theorem extendFiberLog [RegularSpace X] {K : Set X} (hk : IsCompact K)
    (hK : K ⊆ U) (p : Code (unitCoeff D X) U) (h : FiberChernZero D p K)
    (R : X → X) (hR : retractsNear K R) :
    ∃ (V : Opens X) (i : V ≤ U), K ⊆ V ∧ ∃ a : Code (oxCoeff D X) V,
      clQ ((expCoeff D X).mapCode a) = clQ (trim i p) := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨l,hl,hc⟩ := F.chernZero_iff.mp hF
  obtain ⟨J,hJ,r,A,hA,ha⟩ := compact_closed_patches hk F.W F.cover
  let _ : Finite J := hJ
  let W (i : J) : Opens X := ⟨interior (A i),isOpen_interior⟩
  let b (i : J) := F.b (r i)
  let d (i j : J) := extendBranch R (b i - b j) (l (r i) (r j))
  have hd (i j : J) : expFun (d i j) = b i - b j := extendBranch_exp _ _ _
  have hu (x : X) (hx : x ∈ K) (i j : J) (hi : x ∈ A i) (hj : x ∈ A j) :
      d i j ∈ oxCoeff D X x ∧ d i j x = l (r i) (r j) x := by
    obtain ⟨hc',he⟩ := hl (r i) (r j) x hx ((hA i).2 hi) ((hA j).2 hj)
    exact ⟨extendBranch_analytic D hR hx hc' he (F.transition ((hA i).2 hi) ((hA j).2 hj)),
      extendBranch_eq (hR x hx).1 he⟩
  let P (y : X) := y ∈ U ∧ (∃ i, y ∈ W i) ∧
    ∀ i j k : J, y ∈ W i → y ∈ W j → y ∈ W k →
      d i j ∈ oxCoeff D X y ∧ d i j y + d j k y = d i k y
  have happ (x : X) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, P y := by
    obtain ⟨a,ha'⟩ := ha x hx
    refine (U.isOpen.eventually_mem (hK hx)).and
      (((W a).isOpen.eventually_mem ha').mono (fun _ h' => ⟨a,h'⟩) |>.and ?_)
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => ?_
    have hn (m : J) : ∀ᶠ y in 𝓝 x, y ∈ W m → x ∈ A m := by
      by_cases hm : x ∈ A m
      · exact Eventually.of_forall fun _ _ => hm
      · filter_upwards [(hA m).1.isOpen_compl.eventually_mem hm] with y hy
        exact fun hy' => (hy (interior_subset hy')).elim
    by_cases ht : x ∈ A i ∧ x ∈ A j ∧ x ∈ A k
    · obtain ⟨i',j',k'⟩ := ht
      obtain ⟨hi,ei⟩ := hu x hx i j i' j'
      obtain ⟨hj,ej⟩ := hu x hx j k j' k'
      obtain ⟨hk',ek⟩ := hu x hx i k i' k'
      have he : expFun (d i j) + expFun (d j k) = expFun (d i k) := by
        rw [hd,hd,hd,sub_add_sub_cancel]
      have ec : d i j x + d j k x = d i k x := by
        rw [ei,ej,ek]
        exact hc _ _ _ x hx ((hA i).2 i') ((hA j).2 j') ((hA k).2 k')
      have hh : ∀ᶠ y in 𝓝 x, d i j ∈ oxCoeff D X y :=
        near_twice (R := fun y => ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ (d i j) y) hi
      filter_upwards [hh,branch_cocycle_near D hi hj hk' he ec] with y hy hz
      exact fun _ _ _ => ⟨hy,hz⟩
    · filter_upwards [hn i,hn j,hn k] with y yi yj yk
      exact fun a₁ a₂ a₃ => (ht ⟨yi a₁,yj a₂,yk a₃⟩).elim
  let V : Opens X := ⟨interior {y | P y},isOpen_interior⟩
  have hV (y : X) (hy : y ∈ V) : P y := interior_subset (s := {y | P y}) hy
  have hVU : V ≤ U := fun y hy => (hV y hy).1
  refine ⟨V,hVU,fun x hx => mem_interior_iff_mem_nhds.mpr (happ x hx),
    glueBranches D hVU p W b d (fun y hy => (hV y hy).2.1) ?_ hd ?_ ?_⟩
  · exact fun i x hi => F.compat _ x ((hA i).2 (interior_subset hi))
  · exact fun y hy i j hi hj => ((hV y hy).2.2 i j j hi hj hj).1
  · exact fun y hy i j k hi hj hk' => ((hV y hy).2.2 i j k hi hj hk').2

section Products
variable {s : S} {C : Type} [TopologicalSpace C]
    (hf : Continuous f) (b : FamilyChart f s C)

open Classical in
def recenter (x : X) : X :=
  if hx : f x ∈ b.U then back b s b.center (b.chart ⟨x,hx⟩).2 else x

include hf in
theorem recenter_spec : retractsNear {x | f x = s} (recenter b) := by
  intro x hx
  change f x = s at hx
  have hu : f x ∈ b.U := hx.symm ▸ b.center
  have he (z : ↥(f ⁻¹' b.U)) : recenter b z.val = back b s b.center (b.chart z).2 := by
    simp only [recenter,dite_eq_left (show f z.val ∈ b.U from z.property)]
  have hr : recenter b x = x := by
    let z : ↥(f ⁻¹' b.U) := ⟨x,hu⟩
    have hz : (b.chart z).1 = ⟨s,b.center⟩ := Subtype.ext ((b.over z).trans hx)
    change recenter b z.val = z.val
    rw [he,back,← hz,Prod.mk.eta,b.chart.symm_apply_apply]
  refine ⟨hr,?_⟩
  have hc : ContinuousAt (recenter b) x := by
    have hg : Continuous (fun z : ↥(f ⁻¹' b.U) => recenter b z.val) := by
      simp only [he]
      exact continuous_subtype_val.comp (b.chart.symm.continuous.comp
        (continuous_const.prodMk (continuous_snd.comp b.chart.continuous)))
    exact (continuousOn_iff_continuous_domRestrict.mpr hg).continuousAt
      ((b.openSet.preimage hf).mem_nhds hu)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [hr] using hc.tendsto
  · filter_upwards [(b.openSet.preimage hf).eventually_mem hu] with y hy
    rw [recenter,dite_eq_left (show f y ∈ b.U from hy),back_base b]


include b in
theorem saturated_neighborhood [CompactSpace C] {V : Opens X}
    (hV : {x | f x = s} ⊆ V) : ∃ W : Opens S, s ∈ W ∧ ∀ x, f x ∈ W → x ∈ V := by
  let a : ↥b.U := ⟨s,b.center⟩
  let G : (↥b.U × C) → X := fun q => (b.chart.symm q).val
  have hg : Continuous G := continuous_subtype_val.comp b.chart.symm.continuous
  have ht : ({a} ×ˢ (univ : Set C)) ⊆ G ⁻¹' (V : Set X) := by
    rintro ⟨u,z⟩ ⟨hu,_⟩
    change u = a at hu
    subst u
    exact hV (back_base b s b.center z)
  obtain ⟨A,B,ho,_,ha,hb,hab⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ (V.isOpen.preimage hg) ht
  refine ⟨⟨Subtype.val '' A,b.openSet.isOpenEmbedding_subtypeVal.isOpenMap _ ho⟩,
    ⟨a,ha (mem_singleton _),rfl⟩,?_⟩
  rintro x ⟨u,hu,e⟩
  have hx : f x ∈ b.U := e ▸ u.property
  let y : ↥(f ⁻¹' b.U) := ⟨x,hx⟩
  have he : (b.chart y).1 = u := Subtype.ext ((b.over y).trans e.symm)
  have hy : b.chart y ∈ A ×ˢ B := ⟨he.symm ▸ hu,hb (mem_univ _)⟩
  have := hab hy
  change (b.chart.symm (b.chart y)).val ∈ V at this
  rw [b.chart.symm_apply_apply] at this
  exact this

end Products

/-- The exponential image is precisely the vanishing locus of the
fiberwise Chern class, stalk by stalk. -/
theorem expGerm_range [RegularSpace X] (family : SmoothProjectiveCurves f) (s : S)
    (a : ContinuousGerm family.continuous (unitCoeff D X) s) :
    degreeZeroAt D family.continuous s a ↔
      ∃ u, (expCoeff D X).mapGerm family.continuous s u = a := by
  constructor
  · rintro ⟨V,hv,p,rfl,h⟩
    let K := {x | f x = s}
    have hk : IsCompact K :=
      isCompact_iff_compactSpace.mpr (CompactFamilyCharts.compact_regular family s).1
    have hs : K ⊆ preOpen family.continuous V := by
      intro x hx
      change f x ∈ V
      rw [show f x = s from hx]
      exact hv
    let b := (productsOfCurve family).chart s
    obtain ⟨W,iw,hw,q,hq⟩ := extendFiberLog D hk hs p h (recenter b)
      (recenter_spec family.continuous b)
    obtain ⟨A,ha,hA⟩ := saturated_neighborhood b hw
    let T := A ⊓ V
    have ht : s ∈ T := ⟨ha,hv⟩
    have i : preOpen family.continuous T ≤ W := fun x hx => hA x hx.1
    refine ⟨openGerm family.continuous _ T (clQ (trim i q)) ht,?_⟩
    have he := congrArg (resH i) hq
    rw [MapsCoeff.mapGerm_open]
    apply (openGerms_equal family.continuous _ _ _ _).mpr
    exact ⟨T,ht,le_refl _,inf_le_right,he⟩
  · rintro ⟨u,rfl⟩
    exact expGerm_degreeZero D family.continuous s u

section Components
def componentPart (K : Set X) (c : ConnectedComponents ↥K) : Set X :=
  {x | ∃ h : x ∈ K, ConnectedComponents.mk (⟨x,h⟩ : ↥K) = c}

lemma componentPart_open {K : Set X} [LocallyConnectedSpace ↥K] (c : ConnectedComponents ↥K) :
    ∃ W : Opens X, ∀ x : ↥K, x.val ∈ W ↔ ConnectedComponents.mk x = c := by
  have h : IsOpen {x : ↥K | ConnectedComponents.mk x = c} := by
    let _ : DiscreteTopology (ConnectedComponents ↥K) :=
      ConnectedComponents.discreteTopology_iff.mpr (fun _ => isOpen_connectedComponent)
    exact (isOpen_discrete ({c} : Set (ConnectedComponents ↥K))).preimage
      ConnectedComponents.continuous_coe
  obtain ⟨A,ha,he⟩ := isOpen_induced_iff.mp h
  exact ⟨⟨A,ha⟩,fun x => Set.ext_iff.mp he x⟩

theorem fiberChern_mono {K L : Set X} (p : Code (unitCoeff D X) U)
    (h : FiberChernZero D p K) (e : L ⊆ K) : FiberChernZero D p L := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨l,hl,hc⟩ := F.chernZero_iff.mp hF
  let G : LocalFrames D p L :=
    { I := F.I, W := F.W, b := F.b, compat := F.compat, cover := fun x hx => F.cover x (e hx) }
  refine ⟨G,G.chernZero_iff.mpr ⟨l,?_,?_⟩⟩
  · intro i j x hx hi hj
    have h' := hl i j x (e hx) hi hj
    exact ⟨h'.1.mono e,h'.2⟩
  · exact fun i j k x hx => hc i j k x (e hx)

/-- The integral obstruction vanishes precisely when it vanishes
on every connected component. The reverse implication uses the openness
of the components in the fiber and refines the local frames accordingly. -/
theorem fiberChern_components {K : Set X} [LocallyConnectedSpace ↥K]
    (p : Code (unitCoeff D X) U) :
    FiberChernZero D p K ↔
      ∀ c : ConnectedComponents ↥K, FiberChernZero D p (componentPart K c) := by
  classical
  constructor
  · intro h c
    exact fiberChern_mono D p h (fun _ hx => hx.choose)
  intro h
  choose F hF using h
  choose l hl hc using fun c => (F c).chernZero_iff.mp (hF c)
  choose W hW using componentPart_open (K := K)
  have hm (c : ConnectedComponents ↥K) {x : X} (hx : x ∈ K) (hw : x ∈ W c) :
      x ∈ componentPart K c := ⟨hx,(hW c ⟨x,hx⟩).mp hw⟩
  have hs (c : ConnectedComponents ↥K) {x : X} (hw : x ∈ W c) :
      componentPart K c ∈ 𝓝[K] x :=
    mem_nhdsWithin.mpr ⟨W c,(W c).isOpen,hw,fun _ hy => hm c hy.2 hy.1⟩
  let I := Σ c, (F c).I
  let G : LocalFrames D p K :=
    { I := I
      W := fun i => W i.1 ⊓ (F i.1).W i.2
      b := fun i => (F i.1).b i.2
      compat := fun i x hx => (F i.1).compat i.2 x hx.2
      cover := by
        intro x hx
        let c := ConnectedComponents.mk (⟨x,hx⟩ : ↥K)
        have hw := (hW c ⟨x,hx⟩).mpr rfl
        obtain ⟨j,hj⟩ := (F c).cover x (hm c hx hw)
        exact ⟨⟨c,j⟩,hw,hj⟩ }
  let t (i j : I) : X → ℂ :=
    if e : j.1 = i.1 then l i.1 i.2 (e ▸ j.2) else 0
  have he (c : ConnectedComponents ↥K) (i j : (F c).I) :
      t ⟨c,i⟩ ⟨c,j⟩ = l c i j := by simp [t]
  refine ⟨G,G.chernZero_iff.mpr ⟨t,?_,?_⟩⟩
  · rintro ⟨c,i⟩ ⟨d,j⟩ x hx hi hj
    have e : d = c := ((hW d ⟨x,hx⟩).mp hj.1).symm.trans ((hW c ⟨x,hx⟩).mp hi.1)
    subst d
    rw [he]
    obtain ⟨h₁,h₂⟩ := hl c i j x (hm c hx hi.1) hi.2 hj.2
    exact ⟨h₁.mono_of_mem_nhdsWithin (hs c hi.1),h₂⟩
  · rintro ⟨c,i⟩ ⟨d,j⟩ ⟨e,k⟩ x hx hi hj hk
    have ed : d = c := ((hW d ⟨x,hx⟩).mp hj.1).symm.trans ((hW c ⟨x,hx⟩).mp hi.1)
    have ee : e = c := ((hW e ⟨x,hx⟩).mp hk.1).symm.trans ((hW c ⟨x,hx⟩).mp hi.1)
    subst d e
    rw [he,he,he]
    exact hc c i j k x (hm c hx hi.1) hi.2 hj.2 hk.2

end Components

section Smooth
open NonlinearHodge.PaperGeometry.AdaptedFrames
variable (E : Type) [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [ChartedSpace E S] [IsManifold 𝓘(ℂ,E) 1 S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))

include hf surj in
/-- The test on a representative on the total space is exactly the
component-by-component first Chern class test on the curve fiber. -/
theorem degreeZero_components {V : Opens S} {s : S} (hs : s ∈ V)
    (p : Code (unitCoeff D X) (preOpen hf.continuous V)) :
    degreeZeroAt D hf.continuous s (openGerm hf.continuous (unitCoeff D X) V (clQ p) hs) ↔
      ∀ c : ConnectedComponents (CurveFiber f s),
        FiberChernZero D p (componentPart {x | f x = s} c) := by
  let M := ULift.{0} (Fin (Module.finrank ℂ D - Module.finrank ℂ E)) → ℂ
  obtain ⟨_,k,_,_⟩ := holomorphic_submersion_fibers (hf.mdifferentiable (by simp)) surj
  let _ := k.fiberChartedSpace s
  let _ : LocallyConnectedSpace ↥{x | f x = s} :=
    ChartedSpace.locallyConnectedSpace M (Atlas.Fiber f s)
  rw [degreeZero_open]
  exact fiberChern_components D p
end Smooth

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
