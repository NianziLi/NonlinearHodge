import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Algebra.Group.Action.End

/-! # Properness of the joint action, CTW Proposition 4.8

The base action and the kernel action are inputs. Properness of the
kernel action concerns configurations with a varying base point.
-/

noncomputable section

open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {G H X B : Type*} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
  [TopologicalSpace X] [TopologicalSpace B]
  [MulAction G X] [MulAction H B] [ContinuousSMul G X]

/-- Properness lifts from the quotient action and the kernel action
along a homomorphism with continuous local sections. -/
theorem properSMul_of_base_and_kernel
    (p : G →* H) (π : X → B) (π_cont : Continuous π)
    (equivariant : ∀ g x, π (g • x) = p g • π x)
    (sections : ∀ h : H, ∃ s : H → G, ContinuousAt s h ∧ ∀ᶠ b in 𝓝 h, p (s b) = b)
    [ProperSMul H B] [ProperSMul p.ker X] : ProperSMul G X := by
  apply properSMul_iff_continuousSMul_ultrafilter_tendsto.mpr
  refine ⟨inferInstance,?_⟩
  intro F y x limits
  let base : G × X → H × B := fun q => (p q.1,π q.2)
  have hx : Tendsto (Prod.snd : G × X → X) F (𝓝 x) :=
    continuous_snd.continuousAt.tendsto.comp limits
  have hy : Tendsto (fun q : G × X => q.1 • q.2) F (𝓝 y) :=
    continuous_fst.continuousAt.tendsto.comp limits
  have hbase : Tendsto (fun q : H × B => (q.1 • q.2,q.2)) (F.map base) (𝓝 (π y,π x)) := by
    rw [Ultrafilter.coe_map,tendsto_map'_iff]
    change Tendsto (fun q : G × X => (p q.1 • π q.2,π q.2)) F (𝓝 (π y,π x))
    simp_rw [← equivariant]
    exact (π_cont.continuousAt.tendsto.comp hy).prodMk_nhds (π_cont.continuousAt.tendsto.comp hx)
  obtain ⟨b,_,hproj⟩ := (properSMul_iff_continuousSMul_ultrafilter_tendsto.mp
    (inferInstance : ProperSMul H B)).2 (F.map base) (π y) (π x) hbase
  rw [Ultrafilter.coe_map,tendsto_map'_iff] at hproj
  have hp : Tendsto (fun q : G × X => p q.1) F (𝓝 b) := hproj
  obtain ⟨s,sc,spec⟩ := sections b
  let lift : G × X → G := fun q => s (p q.1)
  have nearLift : Tendsto lift F (𝓝 (s b)) := sc.tendsto.comp hp
  have good : ∀ᶠ q : G × X in F, p (lift q) = p q.1 := hp.eventually spec
  classical
  let corrected : G × X → p.ker := fun q =>
    if h : p (lift q) = p q.1 then
      ⟨(lift q)⁻¹ * q.1, by
        rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]⟩
    else 1
  have corrected_eq : ∀ᶠ q : G × X in F, (corrected q : G) = (lift q)⁻¹ * q.1 :=
    good.mono fun q h => by simp only [corrected,dif_pos h]
  let kernelConfig : G × X → p.ker × X := fun q => (corrected q,q.2)
  have hcorrected : Tendsto (fun q : G × X => corrected q • q.2) F (𝓝 ((s b)⁻¹ • y)) := by
    have h := nearLift.inv.smul hy
    apply h.congr'
    filter_upwards [corrected_eq] with q hq
    change (lift q)⁻¹ • (q.1 • q.2) = (corrected q : G) • q.2
    rw [hq,mul_smul]
  have hkernel : Tendsto (fun q : p.ker × X => (q.1 • q.2,q.2)) (F.map kernelConfig)
      (𝓝 ((s b)⁻¹ • y,x)) := by
    rw [Ultrafilter.coe_map,tendsto_map'_iff]
    exact hcorrected.prodMk_nhds hx
  obtain ⟨a,ha,hlimit⟩ := (properSMul_iff_continuousSMul_ultrafilter_tendsto.mp
    (inferInstance : ProperSMul p.ker X)).2 (F.map kernelConfig) ((s b)⁻¹ • y) x hkernel
  rw [Ultrafilter.coe_map,tendsto_map'_iff] at hlimit
  have hK : Tendsto (fun q : G × X => (corrected q : G)) F (𝓝 (a : G)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hlimit
  refine ⟨s b * (a : G),?_,?_⟩
  · change (s b * (a : G)) • x = y
    rw [mul_smul,show (a : G) • x = (s b)⁻¹ • y from ha,smul_inv_smul]
  · apply (nearLift.mul hK).congr'
    filter_upwards [corrected_eq] with q hq
    rw [hq,← mul_assoc,mul_inv_cancel,one_mul]

section LocalModels

variable {K Y W S : Type*} [Group K] [TopologicalSpace K]
  [TopologicalSpace Y] [T2Space Y] [TopologicalSpace S] [T2Space S] [TopologicalSpace W]
  [MulAction K Y] [ContinuousSMul K Y] [MulAction K W] [ProperSMul K W]

/-- A proper model over each base neighborhood gives properness on the
whole family. The same neighborhoods and models are used for both
limits in the properness test. -/
theorem properSMul_of_locally_equivariant_models
    (q : Y → S) (hcont : Continuous q) (invariant : ∀ (k : K) y, q (k • y) = q y)
    (models : ∀ b : S, ∃ A : Set S, IsOpen A ∧ b ∈ A ∧ ∃ f : Y → W,
      ContinuousOn f (q ⁻¹' A) ∧ ∀ (k : K) y, q y ∈ A → f (k • y) = k • f y) :
    ProperSMul K Y := by
  apply properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.mpr
  refine ⟨inferInstance,?_⟩
  intro F z y limits
  have hy : Tendsto (Prod.snd : K × Y → Y) F (𝓝 y) :=
    continuous_snd.continuousAt.tendsto.comp limits
  have hz : Tendsto (fun p : K × Y => p.1 • p.2) F (𝓝 z) :=
    continuous_fst.continuousAt.tendsto.comp limits
  have same : q z = q y := by
    have near := hcont.continuousAt.tendsto.comp hz
    change Tendsto (fun p : K × Y => q (p.1 • p.2)) F (𝓝 (q z)) at near
    simp_rw [invariant] at near
    exact tendsto_nhds_unique near (hcont.continuousAt.tendsto.comp hy)
  obtain ⟨A,openA,point,f,hf,equiv⟩ := models (q y)
  have oy : q ⁻¹' A ∈ 𝓝 y := (openA.preimage hcont).mem_nhds point
  have pointZ : q z ∈ A := same.symm ▸ point
  have oz : q ⁻¹' A ∈ 𝓝 z := (openA.preimage hcont).mem_nhds pointZ
  have fY : ContinuousAt f y := (hf y point).continuousAt oy
  have fZ : ContinuousAt f z := (hf z pointZ).continuousAt oz
  let args : K × Y → K × W := fun p => (p.1,f p.2)
  have test : Tendsto (fun p : K × W => (p.1 • p.2,p.2)) (F.map args) (𝓝 (f z,f y)) := by
    rw [Ultrafilter.coe_map,tendsto_map'_iff]
    apply ((fZ.tendsto.comp hz).prodMk_nhds (fY.tendsto.comp hy)).congr'
    filter_upwards [hy.eventually oy] with p hp
    exact Prod.ext (equiv p.1 p.2 hp) rfl
  obtain ⟨g,_,hg⟩ := (properSMul_iff_continuousSMul_ultrafilter_tendsto.mp
    (inferInstance : ProperSMul K W)).2 (F.map args) (f z) (f y) test
  rw [Ultrafilter.coe_map,tendsto_map'_iff] at hg
  exact ⟨g,hg⟩

end LocalModels

/-- The uniform form of the joint properness criterion. Local
equivariant models for the kernel action may vary from one base
neighborhood to another. -/
theorem properSMul_of_base_and_local_kernel_models
    {W : Type*} [TopologicalSpace W] [T2Space X] [T2Space B]
    (p : G →* H) (π : X → B) (π_cont : Continuous π)
    (equivariant : ∀ g x, π (g • x) = p g • π x)
    (sections : ∀ h : H, ∃ s : H → G, ContinuousAt s h ∧ ∀ᶠ b in 𝓝 h, p (s b) = b)
    [ProperSMul H B] [MulAction p.ker W] [ProperSMul p.ker W]
    (models : ∀ b : B, ∃ A : Set B, IsOpen A ∧ b ∈ A ∧ ∃ f : X → W,
      ContinuousOn f (π ⁻¹' A) ∧ ∀ k : p.ker, ∀ x, π x ∈ A → f (k • x) = k • f x) :
    ProperSMul G X := by
  have invariant (k : p.ker) (x : X) : π (k • x) = π x := by
    change π ((k : G) • x) = π x
    rw [equivariant, MonoidHom.mem_ker.mp k.property, one_smul]
  letI := properSMul_of_locally_equivariant_models π π_cont invariant models
  exact properSMul_of_base_and_kernel p π π_cont equivariant sections

omit [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
  [TopologicalSpace X] [TopologicalSpace B] [ContinuousSMul G X] in
/-- At a point where the base action is free, the gauge stabilizer of a
configuration is exactly its kernel stabilizer. -/
def stabilizerEquivKernel_of_free_base
    (p : G →* H) (π : X → B) (equivariant : ∀ g x, π (g • x) = p g • π x)
    (x : X) (free : ∀ h : H, h • π x = π x → h = 1) :
    MulAction.stabilizer p.ker x ≃* MulAction.stabilizer G x := by
  let includeStabilizer : MulAction.stabilizer p.ker x →* MulAction.stabilizer G x := {
    toFun := fun a => ⟨a.val.val, a.property⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  refine MulEquiv.ofBijective includeStabilizer ⟨?_,?_⟩
  · intro a b eq
    have h := congrArg (fun g : MulAction.stabilizer G x => g.val) eq
    exact Subtype.ext (Subtype.ext h)
  · intro g
    have fixed : p (g : G) • π x = π x :=
      (equivariant g x).symm.trans (congrArg π (MulAction.mem_stabilizer_iff.mp g.property))
    have hker : (g : G) ∈ p.ker := MonoidHom.mem_ker.mpr (free (p g) fixed)
    exact ⟨⟨⟨g,hker⟩,g.property⟩,rfl⟩

section QuotientAction

variable {J : Type*} [Group J] [TopologicalSpace J] [MulAction J X]

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- A proper action that factors through an open quotient of the acting
group induces a proper action of the quotient group. -/
theorem properSMul_of_open_quotient
    (p : G →* J) (hp : IsOpenQuotientMap p) (compatible : ∀ g (x : X), p g • x = g • x)
    [ProperSMul G X] : ProperSMul J X := by
  have c : Continuous (fun q : J × X => q.1 • q.2) := by
    apply (hp.prodMap IsOpenQuotientMap.id).continuous_comp_iff.mp
    change Continuous (fun q : G × X => p q.1 • q.2)
    simpa only [compatible] using (continuous_smul : Continuous (fun q : G × X => q.1 • q.2))
  apply properSMul_iff_continuousSMul_ultrafilter_tendsto.mpr
  refine ⟨⟨c⟩,?_⟩
  intro F y x limits
  obtain ⟨s,hs⟩ := hp.surjective.hasRightInverse
  let lift : J × X → G × X := fun q => (s q.1,q.2)
  have hlift : Tendsto (fun q : G × X => (q.1 • q.2,q.2)) (F.map lift) (𝓝 (y,x)) := by
    rw [Ultrafilter.coe_map,tendsto_map'_iff]
    change Tendsto (fun q : J × X => (s q.1 • q.2,q.2)) F (𝓝 (y,x))
    simp_rw [← compatible (s _), hs _]
    exact limits
  obtain ⟨g,fixed,near⟩ := (properSMul_iff_continuousSMul_ultrafilter_tendsto.mp
    (inferInstance : ProperSMul G X)).2 (F.map lift) y x hlift
  rw [Ultrafilter.coe_map,tendsto_map'_iff] at near
  refine ⟨p g,(compatible g x).trans fixed,?_⟩
  have h := hp.continuous.continuousAt.tendsto.comp near
  change Tendsto (fun q : J × X => p (s q.1)) F (𝓝 (p g)) at h
  have ps (j : J) : p (s j) = j := hs j
  simpa only [ps] using h

end QuotientAction

/-- A normal subgroup acting trivially can be removed from the acting
group. This is used for the center of the gauge group. -/
def actionModuloTrivialSubgroup (N : Subgroup G) [N.Normal]
    (trivial : ∀ (g : N) (x : X), (g : G) • x = x) : MulAction (G ⧸ N) X :=
  MulAction.ofEndHom <| QuotientGroup.lift N MulAction.toEndHom <| fun g hg =>
    MonoidHom.mem_ker.mpr (funext (trivial ⟨g,hg⟩))

omit [ContinuousSMul G X] in
/-- The reduced action by the group modulo its ineffective normal
subgroup is proper. -/
theorem properSMul_modulo_trivial_subgroup (N : Subgroup G) [N.Normal]
    (trivial : ∀ (g : N) (x : X), (g : G) • x = x) [ProperSMul G X] :
    letI := actionModuloTrivialSubgroup N trivial
    ProperSMul (G ⧸ N) X := by
  letI := actionModuloTrivialSubgroup N trivial
  exact properSMul_of_open_quotient (QuotientGroup.mk' N) QuotientGroup.isOpenQuotientMap_mk fun _ _ => rfl

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- Properness restricts to invariant configurations with the subtype
topology, in particular to the stable solution locus. -/
theorem properSMul_on_invariant_subtype [ProperSMul G X]
    {Z : Set X} [MulAction G Z] (compatible : ∀ (g : G) (z : Z), (g • z : Z).val = g • (z : X)) :
    ProperSMul G Z := by
  have cont : Continuous (fun q : G × Z => q.1 • q.2) := by
    apply continuous_induced_rng.2
    change Continuous (fun q : G × Z => (q.1 • q.2 : Z).val)
    simp_rw [compatible]
    exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
  apply properSMul_iff_continuousSMul_ultrafilter_tendsto.mpr
  refine ⟨⟨cont⟩,?_⟩
  intro F y x limits
  let args : G × Z → G × X := fun q => (q.1,q.2.val)
  have incl : Continuous (fun q : Z × Z => (q.1.val,q.2.val)) :=
    continuous_subtype_val.prodMap continuous_subtype_val
  have limitsX : Tendsto (fun q : G × X => (q.1 • q.2,q.2)) (F.map args)
      (𝓝 (y.val,x.val)) := by
    rw [Ultrafilter.coe_map,tendsto_map'_iff]
    change Tendsto (fun q : G × Z => (q.1 • q.2.val,q.2.val)) F (𝓝 (y.val,x.val))
    simp_rw [← compatible]
    exact incl.continuousAt.tendsto.comp limits
  obtain ⟨g,fixed,near⟩ := (properSMul_iff_continuousSMul_ultrafilter_tendsto.mp
    (inferInstance : ProperSMul G X)).2 (F.map args) y.val x.val limitsX
  rw [Ultrafilter.coe_map,tendsto_map'_iff] at near
  exact ⟨g,Subtype.ext ((compatible g x).trans fixed),near⟩

omit [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
  [TopologicalSpace X] [TopologicalSpace B] [ContinuousSMul G X] in
/-- A transporter between regular configurations is regular if the
corresponding statements hold on the base and for kernel transports.
The inverse of a regular lift removes the base transporter. -/
theorem regular_transport_of_base_and_kernel
    (p : G →* H) (π : X → B) (equivariant : ∀ g x, π (g • x) = p g • π x)
    (G₀ : Subgroup G) (H₀ : Subgroup H) (X₀ : Set X) (B₀ : Set B)
    (projection : Set.MapsTo π X₀ B₀)
    (regularAction : ∀ (g : G), g ∈ G₀ → ∀ z ∈ X₀, g • z ∈ X₀)
    (regularBase : ∀ (h : H) b, b ∈ B₀ → h • b ∈ B₀ → h ∈ H₀)
    (regularLift : ∀ h ∈ H₀, ∃ g ∈ G₀, p g = h)
    (regularKernel : ∀ k : G, k ∈ p.ker → ∀ z ∈ X₀, k • z ∈ X₀ → k ∈ G₀)
    {g : G} {x : X} (source : x ∈ X₀) (target : g • x ∈ X₀) :
    g ∈ G₀ := by
  have base : p g ∈ H₀ := regularBase (p g) (π x) (projection source)
    ((equivariant g x) ▸ projection target)
  obtain ⟨s,hs,above⟩ := regularLift (p g) base
  have ker : s⁻¹ * g ∈ p.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,above,inv_mul_cancel]
  have ht : (s⁻¹ * g) • x ∈ X₀ := by
    rw [mul_smul]
    exact regularAction s⁻¹ (G₀.inv_mem hs) (g • x) target
  have reg := regularKernel (s⁻¹ * g) ker x source ht
  simpa only [mul_inv_cancel_left] using G₀.mul_mem hs reg

end NonlinearHodge.PaperGeometry.HitchinSlice
