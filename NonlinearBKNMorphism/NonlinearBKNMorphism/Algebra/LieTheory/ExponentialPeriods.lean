import NonlinearBKNMorphism.Algebra.LieTheory.CentralExponentialChart
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.Algebra.Group.Subgroup

/-! The open image and lattice steps in the connected-center proof.
Compactness forces the real span of the periods to be the whole tangent
space. The discrete full-lattice basis theorem then supplies integer
coordinates, including in dimension zero. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.RealCenter

def integerPoints (r : ℕ) : Set (Fin r → ℝ) :=
  Set.range (fun k : Fin r → ℤ => fun i => (k i : ℝ))

def connectedCenter (K : Type*) [Group K] [TopologicalSpace K] : Set K :=
  (fun z : Subgroup.center K => z.val) '' connectedComponent (1 : Subgroup.center K)

namespace Frame

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [ConnectedSpace K] (C : Frame K E)

/-- Velocities of curves in the subgroup, expressed in the identity
chart of the ambient Lie group. -/
def velocities (S : Set K) : Set E := {v | ∃ f : ℝ → K,
  f 0 = 1 ∧ Tendsto f (𝓝 0) (𝓝 1) ∧
  ContDiffAt ℝ ∞ (fun t => C.read (f t)) 0 ∧
  HasDerivAt (fun t => C.read (f t)) v 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ S}

def imageGroup : Subgroup K where
  carrier := Set.range C.zExp
  one_mem' := ⟨0,C.centralParam.1.zero⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,C.centralParam.2.1 x y⟩
  inv_mem' := by
    rintro _ ⟨x,rfl⟩
    refine ⟨-x,?_⟩
    have h := (C.centralParam.2.1 x (-x)).symm
    rw [add_neg_cancel,C.centralParam.1.zero] at h
    exact mul_left_cancel (h.trans (mul_inv_cancel _).symm)

lemma imageCentral {x : K} (h : x ∈ C.imageGroup) : x ∈ Subgroup.center K := by
  obtain ⟨v,rfl⟩ := h
  exact C.centralParam.2.2 v

lemma continuous_zExp : Continuous C.zExp := by
  obtain ⟨hj,ha,_⟩ := C.centralParam
  apply continuous_iff_continuousAt.mpr
  intro x
  have t : Tendsto (fun y : C.center => y-x) (𝓝 x) (𝓝 0) := by
    have h : Continuous (fun y : C.center => y-x) := continuous_id.sub continuous_const
    simpa only [sub_self] using h.tendsto x
  have h := (hj.tend.comp t).mul_const (C.zExp x)
  change Tendsto C.zExp (𝓝 x) (𝓝 (C.zExp x))
  simpa only [Function.comp_def,← ha,sub_add_cancel,one_mul] using h

lemma imageEq [T2Space K] [CompactSpace K] :
    (C.imageGroup : Set K) = connectedCenter K ∧ IsCompact (C.imageGroup : Set K) := by
  obtain ⟨l,_,_,_,hl⟩ := C.logarithm
  let Z := Subgroup.center K
  let S : Set Z := {z | z.val ∈ C.imageGroup}
  have loc (x : Z) : ∀ᶠ y in 𝓝 x, y ∈ S ↔ x ∈ S := by
    have t : Tendsto (fun y : Z => x⁻¹*y) (𝓝 x) (𝓝 1) := by
      have h : Continuous (fun y : Z => x⁻¹*y) := continuous_const.mul continuous_id
      simpa only [inv_mul_cancel] using h.tendsto x
    have tv : Tendsto (fun y : Z => (x : K)⁻¹*y.val) (𝓝 x) (𝓝 1) :=
      (continuous_subtype_val.tendsto (1 : Z)).comp t
    filter_upwards [tv.eventually hl] with y hy
    have h : (x : K)⁻¹*y.val ∈ C.imageGroup :=
      ⟨l (C.read ((x : K)⁻¹*y.val)),hy (x⁻¹*y).property⟩
    change y.val ∈ C.imageGroup ↔ x.val ∈ C.imageGroup
    constructor
    · intro h'
      simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using
        C.imageGroup.mul_mem h' (C.imageGroup.inv_mem h)
    · intro h'
      simpa only [mul_inv_cancel_left] using C.imageGroup.mul_mem h' h
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx =>
    (loc x).mono fun _ hy => hy.mpr hx
  have hc : IsClosed S := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
    (loc x).mono fun _ hy h => hx (hy.mp h))
  have h1 : (1 : Z) ∈ S := C.imageGroup.one_mem
  let f : C.center → Z := fun v => ⟨C.zExp v,C.centralParam.2.2 v⟩
  have cf : Continuous f := C.continuous_zExp.subtype_mk _
  have he : Set.range f = S := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩; exact ⟨v,rfl⟩
    · intro hz
      obtain ⟨v,hv⟩ := (show z.val ∈ C.imageGroup from hz)
      exact ⟨v,Subtype.ext hv⟩
  have hp : IsPreconnected S := by
    rw [← he]
    simpa only [Set.image_univ] using isPreconnected_univ.image f cf.continuousOn
  have eq : S = connectedComponent (1 : Z) := by
    apply Set.Subset.antisymm (hp.subset_connectedComponent h1)
    intro z hz
    by_contra hn
    have hu : connectedComponent (1 : Z) ⊆ S ∪ Sᶜ := fun y _ => Classical.em (y ∈ S)
    obtain ⟨w,_,hw,hw'⟩ := isPreconnected_connectedComponent S Sᶜ ho hc.isOpen_compl hu
      ⟨1,mem_connectedComponent,h1⟩ ⟨z,hz,hn⟩
    exact hw' hw
  have im : (C.imageGroup : Set K) = (fun z : Z => z.val) '' S := by
    ext x
    constructor
    · intro hx; exact ⟨⟨x,C.imageCentral hx⟩,hx,rfl⟩
    · rintro ⟨z,hz,rfl⟩; exact hz
  have closedZ : IsClosed (Z : Set K) := by
    have hz : (Z : Set K) = ⋂ g : K, {x : K | g*x = x*g} := by
      ext x
      change x ∈ Subgroup.center K ↔ _
      simp only [Subgroup.mem_center_iff,mem_iInter,mem_setOf_eq]
    rw [hz]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp closedZ.isCompact
  constructor
  · rw [im,eq]; rfl
  · rw [im]; exact hc.isCompact.image continuous_subtype_val

lemma velocities_eq [T2Space K] [CompactSpace K] :
    C.velocities (connectedCenter K) = (C.center : Set E) := by
  rw [← C.imageEq.1]
  ext v
  constructor
  · rintro ⟨f,h0,ht,_,hd,hm⟩
    change C.ad v = 0
    apply (C.ad_curve h0 ht hd).unique
    have hc : HasDerivAt (fun _ : ℝ => ContinuousLinearMap.id ℝ E) 0 0 :=
      hasDerivAt_const ..
    apply hc.congr_of_eventuallyEq
    filter_upwards [hm] with t h
    exact C.Ad_center (C.imageCentral h)
  · intro hv
    let z : C.center := ⟨v,hv⟩
    have hj := C.centralParam.1
    have hs : ContDiffAt ℝ ∞ (fun t : ℝ => t • z) 0 :=
      contDiffAt_id.smul contDiffAt_const
    have h0 : (0 : ℝ) • z = 0 := zero_smul ℝ z
    have hs' := smoothChain hj.smooth hs h0
    exact ⟨fun t : ℝ => C.zExp (t • z),(congrArg C.zExp h0).trans hj.zero,
      hj.tend.comp (rayLimit z),hs',along hj.deriv (ray z) h0,
      Eventually.of_forall fun t => ⟨t • z,rfl⟩⟩

/-- The period group and the local inverse of the exponential give a
compact quotient. Projecting onto a complement of the real span of the
periods yields a bounded linear map, which must vanish. -/
lemma spanPeriods [CompactSpace C.imageGroup] (D : Submodule ℤ C.center)
    (hd : ∀ v, v ∈ D ↔ C.zExp v = 1) :
    Submodule.span ℝ (D : Set C.center) = ⊤ := by
  let U := Submodule.span ℝ (D : Set C.center)
  let i : U →L[ℝ] C.center := U.subtype.toContinuousLinearMap
  obtain ⟨p,hp⟩ := splitLinear i (fun _ _ h => Subtype.ext h)
  let P := ContinuousLinearMap.id ℝ C.center - i.comp p
  have ker (v : C.center) : P v = 0 ↔ v ∈ U := by
    change v - i (p v) = 0 ↔ v ∈ U
    rw [sub_eq_zero]
    constructor
    · intro h; rw [h]; exact (p v).property
    · intro h; exact (congrArg i (hp ⟨v,h⟩)).symm
  obtain ⟨hj,ha,_⟩ := C.centralParam
  have same (v w : C.center) (h : C.zExp v = C.zExp w) : P v = P w := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (ker _).mpr
    apply Submodule.subset_span
    apply (hd _).mpr
    exact mul_right_cancel (show C.zExp (v-w) * C.zExp w = 1 * C.zExp w by
      rw [← ha,sub_add_cancel,one_mul,h])
  have pre (x : C.imageGroup) : ∃ v, C.zExp v = x.val := x.property
  choose a aeq using pre
  obtain ⟨l,l0,sl,_,hl⟩ := C.logarithm
  have tl : Tendsto l (𝓝 0) (𝓝 0) := by simpa only [l0] using sl.continuousAt.tendsto
  have cont : Continuous (fun x : C.imageGroup => P (a x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have t : Tendsto (fun y : C.imageGroup => (x : K)⁻¹*y.val) (𝓝 x) (𝓝 1) := by
      have h : Continuous (fun y : C.imageGroup => (x : K)⁻¹*y.val) :=
        continuous_const.mul continuous_subtype_val
      simpa only [inv_mul_cancel] using h.tendsto x
    have h1 := tl.comp (C.read_lim.comp t)
    have h2 : Tendsto (fun y : C.imageGroup => a x + l (C.read ((x : K)⁻¹*y.val)))
        (𝓝 x) (𝓝 (a x)) := by
      simpa only [Function.comp_def,add_zero] using (tendsto_const_nhds (x := a x)).add h1
    apply ((P.continuous.tendsto (a x)).comp h2).congr'
    filter_upwards [t.eventually hl] with y hy
    apply same
    have hz := C.imageCentral (C.imageGroup.mul_mem (C.imageGroup.inv_mem x.property) y.property)
    rw [ha,aeq,hy hz,mul_inv_cancel_left,aeq]
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cont.norm.continuousOn
  have upper (v : C.center) : ‖P v‖ ≤ ‖P (a x)‖ := by
    let y : C.imageGroup := ⟨C.zExp v,⟨v,rfl⟩⟩
    have e : P (a y) = P v := same _ _ (aeq y)
    rw [← e]
    exact hx (mem_univ y)
  have h2 := upper ((2 : ℝ) • a x)
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  apply top_unique
  intro v _
  apply (ker v).mp
  exact norm_eq_zero.mp (le_antisymm (by linarith [upper v]) (norm_nonneg _))

theorem periodBasis [T2Space K] [CompactSpace K] :
    ∃ L : (Fin (Module.finrank ℝ C.center) → ℝ) ≃ₗ[ℝ] C.center,
      ∀ t, C.zExp (L t) = 1 ↔ t ∈ integerPoints (Module.finrank ℝ C.center) := by
  classical
  letI : CompactSpace C.imageGroup := isCompact_iff_compactSpace.mp C.imageEq.2
  obtain ⟨hj,ha,_⟩ := C.centralParam
  let S : AddSubgroup C.center :=
    { carrier := {v | C.zExp v = 1}
      zero_mem' := hj.zero
      add_mem' := by
        intro x y hx hy
        change C.zExp x = 1 at hx
        change C.zExp y = 1 at hy
        change C.zExp (x+y) = 1
        rw [ha,hx,hy,one_mul]
      neg_mem' := by
        intro x hx
        change C.zExp x = 1 at hx
        have h := ha x (-x)
        rw [add_neg_cancel,hj.zero,hx,one_mul] at h
        exact h.symm }
  let D : Submodule ℤ C.center :=
    { carrier := S
      zero_mem' := S.zero_mem
      add_mem' := by intro x y hx hy; exact S.add_mem hx hy
      smul_mem' := by intro n x hx; exact S.zsmul_mem hx n }
  have hd (v : C.center) : v ∈ D ↔ C.zExp v = 1 := Iff.rfl
  obtain ⟨l,l0,_,hl,_⟩ := C.logarithm
  have small : ∀ᶠ v in 𝓝 (0 : C.center), v ∈ D → v = 0 := by
    filter_upwards [hl] with v hv
    intro h
    rw [← hv,(hd v).mp h,C.read_one,l0]
  letI : DiscreteTopology D := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have he : y = x := hy
    subst y
    have ht : Tendsto (fun z : D => z.val-x.val) (𝓝 x) (𝓝 0) := by
      have h : Continuous (fun z : D => z.val-x.val) := continuous_subtype_val.sub continuous_const
      simpa only [sub_self] using h.tendsto x
    filter_upwards [ht.eventually small] with z hz
    exact Subtype.ext (sub_eq_zero.mp (hz (D.sub_mem z.property x.property)))
  letI : IsZLattice ℝ D := ⟨C.spanPeriods D hd⟩
  let b₀ := Module.finBasis ℤ D
  have hdim : Module.finrank ℝ C.center = Module.finrank ℤ D := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis (b₀.ofZLatticeBasis ℝ)
  let b := b₀.reindex (finCongr hdim.symm)
  let B := b.ofZLatticeBasis ℝ
  let L := B.equivFun.symm
  have integral (k : Fin (Module.finrank ℝ C.center) → ℤ) :
      L (fun i => (k i : ℝ)) = (b.equivFun.symm k).val := by
    change B.equivFun.symm (fun i => (k i : ℝ)) = D.subtype (b.equivFun.symm k)
    rw [Module.Basis.equivFun_symm_apply,Module.Basis.equivFun_symm_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,Int.cast_smul_eq_zsmul]
    simp only [B,Module.Basis.ofZLatticeBasis_apply,Submodule.subtype_apply]
  refine ⟨L,?_⟩
  intro t
  rw [← hd]
  constructor
  · intro ht
    let y : D := ⟨L t,ht⟩
    refine ⟨b.equivFun y,L.injective ?_⟩
    exact (integral (b.equivFun y)).trans
      (congrArg (fun z : D => z.val) (b.equivFun.symm_apply_apply y))
  · rintro ⟨k,rfl⟩
    rw [integral]
    exact (b.equivFun.symm k).property

end Frame
end ComplexFiberBundle.Algebra.LieGroups.RealCenter
end
