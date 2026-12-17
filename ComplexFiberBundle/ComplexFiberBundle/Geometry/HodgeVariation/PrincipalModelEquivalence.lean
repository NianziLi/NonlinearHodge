import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFlowDescent

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E P S G ι κ η M L : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    {A : Atlas P E S G ι} {D : Charts S M κ} {H : Charts G L η}

/-- Differentiate both inverse germs of a principal product at one point.
This identifies the total chart space with the direct product of the
base and group models without assuming finite dimensionality in advance. -/
theorem Principal.modelEquiv [Nonempty S] (pr : Principal A D H) :
    Nonempty (E ≃L[ℝ] M × L) := by
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨C⟩ := pr.patches s
  let p := C.σ s
  have hp : A.π p ∈ C.V := by rw [show A.π p = s from C.projects _ C.mem];exact C.mem
  obtain ⟨i,hi⟩ := A.cover p
  obtain ⟨k,hk⟩ := D.cover (A.π p)
  obtain ⟨j,hj⟩ := H.cover (C.ρ p)
  let x := A.c i p
  let y := (D.c k (A.π p),H.c j (C.ρ p))
  have hx : x ∈ (A.c i).target := (A.c i).map_source hi
  have he : (A.c i).symm x = p := (A.c i).left_inv hi
  let f := fun z => (D.c k (A.π ((A.c i).symm z)),H.c j (C.ρ ((A.c i).symm z)))
  let b := fun q : M × L => (D.c k).symm q.1
  let a := fun q : M × L => (H.c j).symm q.2
  let t := fun q => A.R (a q) (C.σ (b q))
  let g := fun q => A.c i (t q)
  have ef : f x = y := by simp only [f,y,he]
  have eb : b y = A.π p := (D.c k).left_inv hk
  have ea : a y = C.ρ p := (H.c j).left_inv hj
  have et : t y = p := by unfold t;rw [ea,eb,C.trivial p hp]
  have eg : g y = x := congrArg (A.c i) et
  have hf : DifferentiableAt ℝ f x :=
    ((pr.projection i k x hx (by rwa [he])).prodMk
      (C.coSmooth i j x hx (by rwa [he]) (by rwa [he]))).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g y :=
    (C.smooth k j i _ _ ((D.c k).map_source hk) ((H.c j).map_source hj)
      (show b y ∈ C.V by rwa [eb])
      (show t y ∈ (A.c i).source by rwa [et])).differentiableAt (by simp)
  have he' : g ∘ f =ᶠ[𝓝 x] id := by
    have hc : Tendsto (A.c i).symm (𝓝 x) (𝓝 p) := by
      simpa only [ContinuousAt,he] using (A.c i).symm.continuousAt hx
    have hb := (A.cπ.tendsto p).comp hc
    have hρ := C.contGroup.continuousAt
      ((C.op.preimage A.cπ).mem_nhds (show p ∈ A.π ⁻¹' C.V from hp))
    filter_upwards [(A.c i).open_target.eventually_mem hx,
      hb.eventually ((D.c k).open_source.eventually_mem hk),
      hb.eventually (C.op.eventually_mem hp),
      (hρ.tendsto.comp hc).eventually ((H.c j).open_source.eventually_mem hj)] with z hz hz₁ hz₂ hz₃
    simp only [Function.comp_apply] at hz₁ hz₂ hz₃
    simp only [Function.comp_apply,f,g,t,a,b,(H.c j).left_inv hz₃,(D.c k).left_inv hz₁,
      C.trivial _ hz₂,(A.c i).right_inv hz,id_eq]
  have he'' : f ∘ g =ᶠ[𝓝 y] id := by
    have hb : ContinuousAt b y :=
      ((D.c k).continuousAt_symm ((D.c k).map_source hk)).comp (f := @Prod.fst M L) continuousAt_fst
    have ha : ContinuousAt a y :=
      ((H.c j).continuousAt_symm ((H.c j).map_source hj)).comp (f := @Prod.snd M L) continuousAt_snd
    have hv : b y ∈ C.V := by rwa [eb]
    have ht : ContinuousAt t y := pr.joint.continuousAt.comp
      (ha.prodMk ((C.cont.continuousAt (C.op.mem_nhds hv)).comp hb))
    filter_upwards [continuous_fst.continuousAt.eventually
        ((D.c k).open_target.eventually_mem ((D.c k).map_source hk)),
      continuous_snd.continuousAt.eventually
        ((H.c j).open_target.eventually_mem ((H.c j).map_source hj)),
      hb.eventually (C.op.eventually_mem hv),
      ht.eventually ((A.c i).open_source.eventually_mem (show t y ∈ _ by rwa [et]))]
      with q h₁ h₂ hv' ht'
    have hπ : A.π (t q) = b q :=
      ((A.fibers (C.σ (b q)) (t q)).mpr ⟨a q,rfl⟩).symm.trans (C.projects _ hv')
    have hρ : C.ρ (t q) = a q := C.inverse _ hv' _
    change (D.c k (A.π ((A.c i).symm (A.c i (t q)))),
      H.c j (C.ρ ((A.c i).symm (A.c i (t q))))) = q
    rw [(A.c i).left_inv ht',hπ,hρ]
    exact Prod.ext ((D.c k).right_inv h₁) ((H.c j).right_inv h₂)
  have h₁ := ((show HasFDerivAt g (fderiv ℝ g y) (f x) from ef.symm ▸ hg.hasFDerivAt).comp
    x hf.hasFDerivAt).unique ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq he')
  have h₂ := ((show HasFDerivAt f (fderiv ℝ f x) (g y) from eg.symm ▸ hf.hasFDerivAt).comp
    y hg.hasFDerivAt).unique ((hasFDerivAt_id (𝕜 := ℝ) y).congr_of_eventuallyEq he'')
  exact ⟨{ (fderiv ℝ f x) with
    invFun := fderiv ℝ g y
    left_inv := fun z => DFunLike.congr_fun h₁ z
    right_inv := fun z => DFunLike.congr_fun h₂ z
    continuous_invFun := (fderiv ℝ g y).continuous }⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
