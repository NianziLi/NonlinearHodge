import ComplexFiberBundle.Geometry.HodgeVariation.ClassifyingType
import ComplexFiberBundle.Geometry.HodgeVariation.JointGroupRegularity

noncomputable section
open Set Filter
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι α F : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)]
    {A : ∀ t, Atlas (V t) E S G ι} {c : T.Pts → α → OpenPartialHomeomorph S ℂ}
    {u : T.Pts → FixedTensor ι E Z} {fr : Marked.Frames T V α Z}

/-- Real smoothness of a holomorphic section written on a surface slice,
as measured in one local smooth trivialization of the underlying bundle. -/
private theorem joint_lift_smooth {P : Type*} [TopologicalSpace P]
    {B : Atlas P E S G ι} {C : OpenPartialHomeomorph S ℂ}
    {v : FixedTensor ι E Z} {σ : ℂ → P} {x : S}
    (h : Principal B D H) (hp : fixedPair B H e F v)
    (hc : x ∈ C.source)
    (hs : ∀ j, x ∈ (D.c j).source →
      ContDiffAt ℝ ∞ (C ∘ (D.c j).symm) (D.c j x))
    (hσ : ∀ᶠ z in 𝓝 (C x), ∃ w, Marked.inFrame B C v σ z w) :
    SmoothGroupAt D H
      (fun y => ((ofPrincipal h).frame x y)⁻¹ * (patch h y).ρ (σ (C y))) x := by
  obtain ⟨_,hf⟩ := hσ.self_of_nhds
  refine section_smooth h (σ ∘ C) ?_ (hf.2.2.1.comp (C.continuousAt hc)) ?_
  · filter_upwards [C.open_source.eventually_mem hc,(C.continuousAt hc).eventually hσ]
      with y hy hy'
    obtain ⟨_,hz⟩ := hy'
    exact hz.2.1.trans (C.left_inv hy)
  · intro i j hi hj
    have hu := inFrame_smooth hσ hp hj
    have ht : ContDiffAt ℝ ∞ ((B.c j) ∘ σ) ((C ∘ (D.c i).symm) (D.c i x)) := by
      rwa [Function.comp_apply,(D.c i).left_inv hi]
    exact ht.comp _ (hs i hi)

/-- The relative curve coordinates have smooth extensions in the ambient
parameter coordinates. This tests the marking even over a singular parameter. -/
def ChartsJoint (T : Parameter) (D : Charts S (Fin 2 → ℝ) κ)
    (c : T.Pts → α → OpenPartialHomeomorph S ℂ) : Prop :=
  ∀ i (p : S × T.Pts) j, p.1 ∈ (c p.2 i).source → p.1 ∈ (D.c j).source →
    ∃ u : (Fin 2 → ℝ) × Coord T.dim → ℂ,
      ContDiffAt ℝ ∞ u (D.c j p.1,p.2.val) ∧
      ∀ᶠ q in 𝓝 p, c q.2 i q.1 = u (D.c j q.1,q.2.val)

variable [FiniteDimensional ℂ Z]

/-- On each overlap the actual ratio of the frames is locally a holomorphic
change of frame composed with the marked curve coordinates. Compose their
ambient extensions to retain joint smoothness, and record which original
frame on the relative curve realizes each of the local trivializations. -/
theorem joint_family_of_frames (h : ∀ t, Principal (A t) D H)
    (hp : ∀ t, fixedPair (A t) H e F (u t))
    (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H u fr)
    (hc : Marking T D c) (hs : ChartsJoint T D c) (t₀ : T.Pts) :
    ∃ (B : Family (fun t => ofPrincipal (h t)) t₀) (J : S → α) (z : S → Marked.Loc T),
      (∀ i j p, p ∈ B.U i → p ∈ B.U j →
        JointAt D H (fun t : T.Pts => t.val) (fun q => (B.frame i q)⁻¹ * B.frame j q) p) ∧
      ∀ i p, p ∈ B.U i → p.1 ∈ (c p.2 (J i)).source ∧
        (c p.2 (J i) p.1,p.2) ∈ fr.domain (J i) (z i) ∧
        B.frame i p = (patch (h p.2) p.1).ρ
          (fr.lift (J i) (z i) p.2 (c p.2 (J i) p.1)) := by
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  choose I hI using hc.cover t₀
  let L (i : S) (p : S × T.Pts) : Marked.Loc T := (c p.2 (I i) p.1,p.2)
  let z (i : S) := L i (i,t₀)
  let U (i : S) := {p : S × T.Pts | p.1 ∈ (c p.2 (I i)).source ∧
    L i p ∈ fr.domain (I i) (z i)}
  let σ (i : S) (p : S × T.Pts) : V p.2 := fr.lift (I i) (z i) p.2 (c p.2 (I i) p.1)
  let B (i : S) (p : S × T.Pts) := (patch (h p.2) p.1).ρ (σ i p)
  have hl (i : S) (p : S × T.Pts) (hi : p.1 ∈ (c p.2 (I i)).source) :
      ContinuousAt (L i) p := (hc.cont (I i) p hi).prodMk_nhds continuousAt_snd
  have op (i : S) : IsOpen (U i) := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp'
    exact inter_mem ((hc.op (I i)).mem_nhds hp'.1) ((hl i p hp'.1).preimage_mem_nhds
      ((hf.1 (I i) (z i)).1.mem_nhds hp'.2))
  have hπ (i : S) (p : S × T.Pts) (hi : p ∈ U i) : (A p.2).π (σ i p) = p.1 :=
    (hf.2.1 (I i) (z i) (L i p) hi.2).1.2.1.trans ((c p.2 (I i)).left_inv hi.1)
  have htr (i j : S) (p : S × T.Pts) (hi : p ∈ U i) :
      Marked.transition (D := T) (X := fun _ => S) c (I i) (I j) (L i p) = L j p := by
    unfold Marked.transition L
    simp only [(c p.2 (I i)).left_inv hi.1]
  have joint (i j : S) (p : S × T.Pts) (hi : p ∈ U i) (hj : p ∈ U j) :
      JointAt D H (fun t : T.Pts => t.val) (fun q => (B i q)⁻¹ * B j q) p := by
    have hm : Marked.meets (D := T) (X := fun _ => S) c (I i) (I j) (L i p) := by
      change (c p.2 (I i)).symm (c p.2 (I i) p.1) ∈ (c p.2 (I j)).source
      rw [(c p.2 (I i)).left_inv hi.1]
      exact hj.1
    have hd : Marked.transition (D := T) (X := fun _ => S) c (I i) (I j) (L i p) ∈
        fr.domain (I j) (z j) := by rw [htr i j p hi]; exact hj.2
    obtain ⟨g,hg,he⟩ := hf.2.2 (I i) (z i) (I j) (z j) (L i p) hi.2 hm hd
    have heq : (fun q => (B i q)⁻¹ * B j q) =ᶠ[𝓝 p] g ∘ L i := by
      filter_upwards [(op i).eventually_mem hi,(hl i p hi.1).eventually he] with q hq e'
      apply frame_ratio (h q.2) (hπ i q hq)
      rw [htr i j q hq] at e'
      exact e'
    refine ⟨(hg.1.comp (hl i p hi.1)).congr heq.symm,?_⟩
    intro k l hk hl'
    have hj' : g (L i p) ∈ (H.c l).source := by
      rw [heq.self_of_nhds] at hl'
      exact hl'
    obtain ⟨a,ha,ha'⟩ := hs (I i) p k hi.1 hk
    obtain ⟨f,hd,hf'⟩ := hg.2 l hj'
    have hreal := contDiffAt_of_eventually_differentiableAt hd
    change ContDiffAt ℝ ∞ f (c p.2 (I i) p.1,p.2.val) at hreal
    rw [ha'.self_of_nhds] at hreal
    let m := fun x : (Fin 2 → ℝ) × Coord T.dim => (a x,x.2)
    have hm' : ContDiffAt ℝ ∞ m (D.c k p.1,p.2.val) := ha.prodMk contDiffAt_snd
    refine ⟨f ∘ m,hreal.comp (f := m) (D.c k p.1,p.2.val) hm',?_⟩
    filter_upwards [heq,ha',(hl i p hi.1).eventually hf'] with q hq hq' hq''
    change H.c l (g (L i q)) = f (c q.2 (I i) q.1,q.2.val) at hq''
    rw [hq'] at hq''
    exact (congrArg (H.c l) hq).trans hq''
  refine ⟨⟨U,op,fun i => ⟨hI i,(hf.1 (I i) (z i)).2
    ((c t₀ (I i)).map_source (hI i))⟩,B,fun i j p hi hj => (joint i j p hi hj).1,?_⟩,
    I,z,joint,fun _ _ hi => ⟨hi.1,hi.2,rfl⟩⟩
  · intro i p hi
    have hσ : ∀ᶠ w in 𝓝 (c p.2 (I i) p.1), ∃ v,
        Marked.inFrame (A p.2) (c p.2 (I i)) (u p.2) (fr.lift (I i) (z i) p.2) w v := by
      have hz : ContinuousAt (fun w : ℂ => (w,p.2)) (c p.2 (I i) p.1) := by fun_prop
      filter_upwards [hz.eventually ((hf.1 (I i) (z i)).1.eventually_mem hi.2)] with w hw
      exact ⟨_,(hf.2.1 (I i) (z i) (w,p.2) hw).1⟩
    exact joint_lift_smooth (h p.2) (hp p.2) hi.1
      (fun j hj => hc.smooth p.2 (I i) j p.1 hi.1 hj) hσ

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
