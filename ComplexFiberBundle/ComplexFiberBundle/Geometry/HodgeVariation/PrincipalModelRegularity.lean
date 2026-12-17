import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalPatchTopology
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E P S G ι κ η Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    {A : Atlas P E S G ι} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η}

theorem Principal.modelFinite [Nonempty S] [FiniteDimensional ℂ Z]
    (pr : Principal A D H) : FiniteDimensional ℝ E := by
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨C⟩ := pr.patches s
  let p := C.σ s
  have hp : A.π p ∈ C.V := by rw [show A.π p = s from C.projects _ C.mem];exact C.mem
  obtain ⟨i,hi⟩ := A.cover p
  obtain ⟨k,hk⟩ := D.cover (A.π p)
  obtain ⟨j,hj⟩ := H.cover (C.ρ p)
  let x := A.c i p
  have hx : x ∈ (A.c i).target := (A.c i).map_source hi
  have he : (A.c i).symm x = p := (A.c i).left_inv hi
  let f := fun z => (D.c k (A.π ((A.c i).symm z)),H.c j (C.ρ ((A.c i).symm z)))
  let g := fun y : (Fin 2 → ℝ) × Z => A.c i
    (A.R ((H.c j).symm y.2) (C.σ ((D.c k).symm y.1)))
  have hf : DifferentiableAt ℝ f x :=
    ((pr.projection i k x hx (by rwa [he])).prodMk
      (C.coSmooth i j x hx (by rwa [he]) (by rwa [he]))).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g (f x) := by
    have hf' : f x = (D.c k (A.π p),H.c j (C.ρ p)) := by simp only [f,he]
    rw [hf']
    apply (C.smooth k j i _ _ ((D.c k).map_source hk) ((H.c j).map_source hj)
      (by rwa [(D.c k).left_inv hk]) (by
        rw [(H.c j).left_inv hj,(D.c k).left_inv hk,C.trivial p hp]
        exact hi)).differentiableAt
    simp
  have hπ := A.cπ.continuousAt (x := p)
  have hρ := C.contGroup.continuousAt
    ((C.op.preimage A.cπ).mem_nhds (show p ∈ A.π ⁻¹' C.V from hp))
  have hc : Tendsto (A.c i).symm (𝓝 x) (𝓝 p) := by
    simpa only [ContinuousAt,he] using (A.c i).symm.continuousAt hx
  have he' : g ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [(A.c i).open_target.eventually_mem hx,
      (hπ.tendsto.comp hc).eventually ((D.c k).open_source.eventually_mem hk),
      (hπ.tendsto.comp hc).eventually (C.op.eventually_mem hp),
      (hρ.tendsto.comp hc).eventually ((H.c j).open_source.eventually_mem hj)] with z hz hz₁ hz₂ hz₃
    simp only [Function.comp_apply] at hz₁ hz₂ hz₃
    simp only [Function.comp_apply,f,g,(H.c j).left_inv hz₃,(D.c k).left_inv hz₁,
      C.trivial _ hz₂,(A.c i).right_inv hz,id_eq]
  have hd := (hg.hasFDerivAt.comp x hf.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq he')
  have hl : Function.LeftInverse (fderiv ℝ g (f x)) (fderiv ℝ f x) :=
    fun y => DFunLike.congr_fun hd y
  let _ : FiniteDimensional ℝ Z := FiniteDimensional.trans ℝ ℂ Z
  exact FiniteDimensional.of_injective (fderiv ℝ f x).toLinearMap hl.injective

theorem Principal.regularity [Nonempty S] [CompactSpace S] [T2Space S]
    [SecondCountableTopology S] [T2Space G] [SecondCountableTopology G]
    [FiniteDimensional ℂ Z] (pr : Principal A D H) :
    T2Space P ∧ SecondCountableTopology P ∧ FiniteDimensional ℝ E :=
  ⟨pr.hausdorff,pr.secondCountable,pr.modelFinite⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
