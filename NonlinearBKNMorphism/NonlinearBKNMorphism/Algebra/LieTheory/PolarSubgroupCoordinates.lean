import NonlinearBKNMorphism.Algebra.LieTheory.CompactFormPolarRetraction
import NonlinearBKNMorphism.Algebra.LieTheory.MatrixSubgroupAtlas

/-!
Li–Sheng, Associated bundles, Definition 2.34, line 1051.
The straightening chart of the unitary subgroup is normalized by its
derivative. Its restriction to the prescribed real form is lifted through
the sheet containing the identity of the original group.
-/

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.Algebra.CompactFormPolarRetraction
open NzLean.Algebra.RealFormDifferentialExtension
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.CompactIntegration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]

private theorem tangentInvariant (B : E →L[ℂ] Op E) (V : Submodule ℝ E)
    (K : Set (Op E)) (ht : ∀ D, RealTangent K D ↔ ∃ x ∈ V, B x = D)
    (e : OpenPartialHomeomorph (Op E) (Op E)) (L : Op E ≃L[ℝ] Op E)
    (e0 : e 0 = 1) (se : ContDiff ℝ ∞ e)
    (de : HasFDerivAt e (L : Op E →L[ℝ] Op E) 0)
    (he : ∀ᶠ z in 𝓝 (0 : Op E), e z ∈ K ↔ z ∈ adImage B V) :
    (∀ z ∈ adImage B V, L z ∈ adImage B V) ∧
    ∀ z ∈ adImage B V, L.symm z ∈ adImage B V := by
  letI : FiniteDimensional ℝ (Op E) := FiniteDimensional.trans ℝ ℂ (Op E)
  let W := adImage B V
  have fw (z : Op E) (hz : z ∈ W) : L z ∈ W := by
    change ∃ x ∈ V, B x = L z
    apply (ht _).mp
    have d : HasDerivAt (fun t : ℝ => t • z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
    have s : ContDiff ℝ ∞ (fun t : ℝ => t • z) := contDiff_id.smul contDiff_const
    have t0 : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using s.continuous.tendsto 0
    have de' : HasFDerivAt e (L : Op E →L[ℝ] Op E) ((0 : ℝ) • z) := by
      rw [zero_smul]
      exact de
    have dc : HasDerivAt (e ∘ (fun t : ℝ => t • z))
        ((L : Op E →L[ℝ] Op E) z) (0 : ℝ) := by
      refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ d
      exact de'
    refine ⟨e ∘ (fun t : ℝ => t • z),?_,dc,(se.comp s).contDiffAt,?_⟩
    · simp only [Function.comp_apply,zero_smul,e0]
    · filter_upwards [t0.eventually he] with t ht'
      exact ht'.mpr (W.smul_mem t hz)
  let l : W →ₗ[ℝ] W :=
    { toFun := fun x => ⟨L x,fw _ x.property⟩
      map_add' := fun x y => Subtype.ext (map_add L x.val y.val)
      map_smul' := fun r x => Subtype.ext (map_smul L r x.val) }
  have hi : Function.Injective l := by
    intro x y h
    exact Subtype.ext (L.injective (congrArg Subtype.val h))
  have hs : Function.Surjective l := LinearMap.surjective_of_injective hi
  refine ⟨fw,?_⟩
  intro z hz
  obtain ⟨w,hw⟩ := hs ⟨z,hz⟩
  have eq : L w.val = z := congrArg Subtype.val hw
  rw [← eq,L.symm_apply_apply]
  exact w.property

private theorem polarCoordinates (B : E →L[ℂ] Op E) (V : Submodule ℝ E)
    (A K : Set (Op E)) (hK : ClosedRealLieSubgroup A K (adImage B V))
    (h1 : (1 : Op E) ∈ K) (ht : ∀ D, RealTangent K D ↔ ∃ x ∈ V, B x = D)
    (Q : Op E →L[ℝ] V) (hQ : ∀ x : V, Q (B x) = x) :
    ∃ (u : V → Op E) (θ : Op E → V), u 0 = 1 ∧ θ 1 = 0 ∧
      ContDiff ℝ ∞ u ∧ HasFDerivAt u ((B.restrictScalars ℝ).comp V.subtypeL) 0 ∧
      (∀ᶠ a in 𝓝 (1 : Op E), ContDiffAt ℝ ∞ θ a ∧ (a ∈ K → u (θ a) = a)) ∧
      ∀ᶠ x in 𝓝 (0 : V), u x ∈ K ∧ θ (u x) = x := by
  letI : FiniteDimensional ℝ (Op E) := FiniteDimensional.trans ℝ ℂ (Op E)
  obtain ⟨e,L,h0,e0,se,de,si,he⟩ := hK.2.2.2.2.2 1 h1
  obtain ⟨fw,bw⟩ := tangentInvariant B V K ht e L e0 se de he
  let D : V →L[ℝ] Op E := (B.restrictScalars ℝ).comp V.subtypeL
  let R : V →L[ℝ] Op E := (L.symm : Op E →L[ℝ] Op E).comp D
  let u : V → Op E := fun x => e (R x)
  let θ : Op E → V := fun a => Q (L (e.symm a))
  have e1 : (1 : Op E) ∈ e.target := by rw [← e0]; exact e.map_source h0
  have es : e.symm 1 = 0 := by rw [← e0,e.left_inv h0]
  have qd (x : V) : Q (D x) = x := hQ x
  have u0 : u 0 = 1 := by change e (R 0) = 1; rw [map_zero,e0]
  have θ1 : θ 1 = 0 := by change Q (L (e.symm 1)) = 0; rw [es,map_zero,map_zero]
  have du : HasFDerivAt u D 0 := by
    have hd : HasFDerivAt e (L : Op E →L[ℝ] Op E) (R 0) := by
      rw [map_zero]
      exact de
    have h := hd.comp (0 : V) R.hasFDerivAt
    have eq : (L : Op E →L[ℝ] Op E).comp R = D := by
      apply ContinuousLinearMap.ext
      intro x
      exact L.apply_symm_apply (D x)
    rw [eq] at h
    exact h
  refine ⟨u,θ,u0,θ1,se.comp R.contDiff,du,?_,?_⟩
  · have te : Tendsto e.symm (𝓝 1) (𝓝 (0 : Op E)) := by
      rw [← es]
      exact e.symm.continuousAt e1
    filter_upwards [smoothInverseNear e e1 se si,e.open_target.mem_nhds e1,
      te.eventually he] with a ha hat hak
    refine ⟨Q.contDiff.contDiffAt.comp a
      ((L : Op E →L[ℝ] Op E).contDiff.contDiffAt.comp a ha),?_⟩
    intro hmem
    have hm : e.symm a ∈ adImage B V := hak.mp (by rw [e.right_inv hat]; exact hmem)
    obtain ⟨x,hx,hxe⟩ := fw _ hm
    let y : V := ⟨x,hx⟩
    have hy : D y = L (e.symm a) := hxe
    have hθ : θ a = y := by
      change Q (L (e.symm a)) = y
      rw [← hy,qd]
    change e (L.symm (D (θ a))) = a
    rw [hθ,hy,L.symm_apply_apply,e.right_inv hat]
  · have tr : Tendsto R (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using R.continuous.tendsto 0
    filter_upwards [tr.eventually he,tr.eventually (e.open_source.mem_nhds h0)] with x hx hx'
    constructor
    · apply hx.mpr
      exact bw (D x) ⟨x.val,x.property,rfl⟩
    · change Q (L (e.symm (e (R x)))) = x
      rw [e.left_inv hx']
      change Q (L (L.symm (D x))) = x
      rw [L.apply_symm_apply,qd]

variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]

private theorem chartFromSheet (F : G →* Op E) (A K : Set (Op E))
    (hs : CoveringSheets F A) (hsub : K ⊆ A) (P : Subgroup G)
    (hp : ∀ g, g ∈ P ↔ F g ∈ K) (V : Submodule ℝ E)
    (u : V → Op E) (θ : Op E → V) (u0 : u 0 = 1) (θ1 : θ 1 = 0)
    (su : ContDiff ℝ ∞ u)
    (hθ : ∀ᶠ a in 𝓝 (1 : Op E), ContDiffAt ℝ ∞ θ a ∧ (a ∈ K → u (θ a) = a))
    (hu : ∀ᶠ x in 𝓝 (0 : V), u x ∈ K ∧ θ (u x) = x) :
    ∃ c : OpenPartialHomeomorph P V, (1 : P) ∈ c.source ∧ c 1 = 0 ∧
      (∀ g : P, c g = θ (F g.val)) ∧
      (∀ g ∈ c.source, ContDiffAt ℝ ∞ θ (F g.val)) ∧
      ∀ z ∈ c.target, F (c.symm z).val = u z := by
  classical
  have h1 : (1 : Op E) ∈ A := by
    rw [← map_one F]
    exact hsub ((hp 1).mp P.one_mem)
  obtain ⟨W,hw,hw1,U,sheet,h,_⟩ := hs.2 1 h1
  obtain ⟨hU,ho,hc,_,hback,hfor⟩ := h 1 (map_one F)
  let s := sheet 1
  let l : V → P := fun x => if h : s (u x) ∈ P then ⟨s (u x),h⟩ else 1
  let f : P → V := fun g => θ (F g.val)
  have f1 : f 1 = 0 := by change θ (F 1) = 0; rw [map_one,θ1]
  have tu : Tendsto u (𝓝 0) (𝓝 1) := by rw [← u0]; exact su.continuous.tendsto 0
  have he : ∀ᶠ x in 𝓝 (0 : V), u x ∈ W ∩ A ∧ (l x : G) = s (u x) ∧
      F (l x : G) = u x ∧ f (l x) = x := by
    filter_upwards [hu,tu.eventually (hw.mem_nhds hw1)] with x hx hx'
    have hm : u x ∈ W ∩ A := ⟨hx',hsub hx.1⟩
    have sec : F (s (u x)) = u x := (hfor _ hm).2
    have mem : s (u x) ∈ P := (hp _).mpr (by rw [sec]; exact hx.1)
    have val : (l x : G) = s (u x) := by dsimp only [l]; rw [dif_pos mem]
    have pval : F (l x : G) = u x := (congrArg F val).trans sec
    exact ⟨hm,val,pval,(congrArg θ pval).trans hx.2⟩
  have cf : Continuous (fun g : P => F g.val) := hs.1.comp continuous_subtype_val
  have tf : Tendsto (fun g : P => F g.val) (𝓝 1) (𝓝 1) := by
    simpa only [Subgroup.coe_one,map_one] using cf.tendsto 1
  have tg : ∀ᶠ g in 𝓝 (1 : P), g.val ∈ U 1 :=
    (continuous_subtype_val.tendsto (1 : P)).eventually (ho.mem_nhds hU)
  have hf : ∀ᶠ g in 𝓝 (1 : P), ContinuousAt f g ∧
      ContDiffAt ℝ ∞ θ (F g.val) ∧ l (f g) = g := by
    filter_upwards [tf.eventually hθ,tg] with g hg hg'
    refine ⟨hg.1.continuousAt.comp (f := fun y : P => F y.val) cf.continuousAt,
      hg.1,?_⟩
    have heq : u (f g) = F g.val := hg.2 ((hp _).mp g.property)
    have eq : s (u (f g)) = g.val := by rw [heq]; exact (hback _ hg').2
    have hm : s (u (f g)) ∈ P := by rw [eq]; exact g.property
    apply Subtype.ext
    dsimp only [l]
    rw [dif_pos hm]
    exact eq
  obtain ⟨S,hS,oS,s1⟩ := mem_nhds_iff.mp hf
  obtain ⟨T,hT,oT,t0⟩ := mem_nhds_iff.mp he
  have cl (x : V) (hx : x ∈ T) : ContinuousAt l x := by
    have tx : Tendsto u (𝓝 x) (𝓝[W ∩ A] (u x)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨su.continuous.continuousAt,?_⟩
      filter_upwards [oT.mem_nhds hx] with z hz using (hT hz).1
    have ts : Tendsto (s ∘ u) (𝓝 x) (𝓝 (s (u x))) :=
      (hc _ (hT hx).1).tendsto.comp tx
    have tv : Tendsto (fun y => (l y : G)) (𝓝 x) (𝓝 (l x : G)) := by
      rw [(hT hx).2.1]
      apply ts.congr'
      filter_upwards [oT.mem_nhds hx] with z hz using (hT hz).2.1.symm
    exact tendsto_subtype_rng.mpr tv
  let c : OpenPartialHomeomorph P V :=
    { toFun := f
      invFun := l
      source := S ∩ f ⁻¹' T
      target := T ∩ l ⁻¹' S
      map_source' := by
        intro g hg
        refine ⟨hg.2,?_⟩
        change l (f g) ∈ S
        rw [(hS hg.1).2.2]
        exact hg.1
      map_target' := by
        intro x hx
        refine ⟨hx.2,?_⟩
        change f (l x) ∈ T
        rw [(hT hx.1).2.2.2]
        exact hx.1
      left_inv' := by intro g hg; exact (hS hg.1).2.2
      right_inv' := by intro x hx; exact (hT hx.1).2.2.2
      open_source := by
        apply isOpen_iff_mem_nhds.mpr
        intro g hg
        exact inter_mem (oS.mem_nhds hg.1)
          ((hS hg.1).1.preimage_mem_nhds (oT.mem_nhds hg.2))
      open_target := by
        apply isOpen_iff_mem_nhds.mpr
        intro x hx
        exact inter_mem (oT.mem_nhds hx.1)
          ((cl x hx.1).preimage_mem_nhds (oS.mem_nhds hx.2))
      continuousOn_toFun := fun _ hg => (hS hg.1).1.continuousWithinAt
      continuousOn_invFun := fun x hx => (cl x hx.1).continuousWithinAt }
  refine ⟨c,⟨s1,?_⟩,f1,fun _ => rfl,fun _ hg => (hS hg.1).2.1,
    fun _ hz => (hT hz.1).2.2.1⟩
  change f 1 ∈ T
  rw [f1]
  exact t0

/-- A real Lie group structure on the subgroup with its inherited topology.
The differential of the inclusion is the prescribed linear inclusion, and
its intrinsic bracket agrees with the ambient bracket. -/
def RealizesForm (B : E →L[ℂ] Op E) (V : Submodule ℝ E) (P : Subgroup G) : Prop :=
  ∃ a : ChartedSpace V P,
    letI : ChartedSpace V P := a
    LieGroup 𝓘(ℝ,V) ∞ P ∧
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ P.subtype ∧
    (∀ x : V, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) P.subtype 1 x = x.val) ∧
    ∀ x y : V, (tangentBracket ℝ V P x y).val = B x.val y.val

theorem realizePolarSubgroup [IsTopologicalGroup G] [LieGroup 𝓘(ℂ,E) ∞ G]
    (F : G →* Op E) (B : E →L[ℂ] Op E)
    (hF : ∀ g, F g = mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (fun y => MulAut.conj g y) 1)
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Op E) F)
    (hd : mfderiv 𝓘(ℂ,E) 𝓘(ℂ,Op E) F 1 = B) (hi : Function.Injective B)
    (hcomm : ∀ x y, B (B x y) = B x * B y - B y * B x)
    (V : Submodule ℝ E) (A K : Set (Op E)) (hs : CoveringSheets F A)
    (hK : ClosedRealLieSubgroup A K (adImage B V))
    (ht : ∀ D, RealTangent K D ↔ ∃ x ∈ V, B x = D)
    (P : Subgroup G) (hp : ∀ g, g ∈ P ↔ F g ∈ K) : RealizesForm B V P := by
  letI : FiniteDimensional ℝ (Op E) := FiniteDimensional.trans ℝ ℂ (Op E)
  let D : V →L[ℝ] Op E := (B.restrictScalars ℝ).comp V.subtypeL
  have di : Function.Injective D := by
    intro x y h
    exact Subtype.ext (hi h)
  obtain ⟨Q,hQ⟩ := splitInjection D di
  have h1 : (1 : Op E) ∈ K := by rw [← map_one F]; exact (hp 1).mp P.one_mem
  obtain ⟨u,θ,u0,θ1,su,du,hθ,hu⟩ := polarCoordinates B V A K hK h1 ht Q hQ
  obtain ⟨c,hc,c0,coord,reg,img⟩ := chartFromSheet F A K hs hK.1 P hp V u θ u0 θ1 su hθ hu
  obtain ⟨j,sj,hj⟩ := hK.2.2.2.2.1
  let ρ : P →* Op E := F.comp P.subtype
  have jin (g : P) : j (ρ g) = ρ (g⁻¹) := by
    have hleft : j (ρ g) * ρ g = 1 := (hj _ ((hp _).mp g.property)).2.1
    have hright : ρ g * ρ (g⁻¹) = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    calc
      j (ρ g) = j (ρ g) * (ρ g * ρ (g⁻¹)) := by rw [hright,mul_one]
      _ = ρ (g⁻¹) := by rw [← mul_assoc,hleft,one_mul]
  obtain ⟨a,hLie,hzero,htrans,he,hbr⟩ :=
    matrixSubgroupAtlas ρ c hc c0 u θ j D Q hQ u0 su du sj jin coord reg img
  letI : ChartedSpace V P := a
  letI : LieGroup 𝓘(ℝ,V) ∞ P := hLie
  obtain ⟨smooth,der⟩ := smoothSubgroupInclusion F (smoothAdjointChart F hF)
    hf B hd hi P.subtype continuous_subtype_val V.subtypeL u su du hzero htrans he
  refine ⟨a,hLie,smooth,der,?_⟩
  intro x y
  exact hi ((hbr x y).trans (hcomm x.val y.val).symm)

end ComplexFiberBundle.Algebra.LieGroups.CompactIntegration
end