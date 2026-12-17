import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFlowDescent

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E M L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {P S G ι κ η : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G]
    {A : Atlas P E S G ι} {D : Charts S M κ} {H : Charts G L η}

/-- Local expression of the principal projection. -/
def principalProjection (A : Atlas P E S G ι) (D : Charts S M κ)
    (i : ι) (k : κ) (x : E) : M := D.c k (A.π ((A.c i).symm x))

variable {i : ι} {k : κ} {x : E}

/-- A local smooth section through an arbitrary prescribed point in the
principal chart, obtained by fixing the group coordinate in a principal patch. -/
theorem Principal.local_projection_section (pr : Principal A D H)
    (hx : x ∈ (A.c i).target) (hk : A.π ((A.c i).symm x) ∈ (D.c k).source) :
    let y := principalProjection A D i k x
    ∃ σ : M → E, σ y = x ∧ ∀ᶠ z in 𝓝 y,
      σ z ∈ (A.c i).target ∧ A.π ((A.c i).symm (σ z)) ∈ (D.c k).source ∧
      ContDiffAt ℝ ∞ σ z ∧ principalProjection A D i k (σ z) = z := by
  intro y
  let p := (A.c i).symm x
  obtain ⟨C⟩ := pr.patches (A.π p)
  let g := C.ρ p
  obtain ⟨j,hj⟩ := H.cover g
  let s := fun z => A.R g (C.σ ((D.c k).symm z))
  have hy : y ∈ (D.c k).target := (D.c k).map_source hk
  have he : (D.c k).symm y = A.π p := (D.c k).left_inv hk
  have hs : s y = p := by simp only [s,he,g,C.trivial _ C.mem]
  have hp : p ∈ (A.c i).source := (A.c i).map_target hx
  have hv : (D.c k).symm y ∈ C.V := he.symm ▸ C.mem
  have hc : ContinuousAt (C.σ ∘ (D.c k).symm) y :=
    (C.cont.continuousAt (C.op.mem_nhds hv)).comp ((D.c k).symm.continuousAt hy)
  have hs' : ContinuousAt s y :=
    pr.joint.continuousAt.comp (f := fun z => (g,C.σ ((D.c k).symm z)))
      (continuousAt_const.prodMk_nhds hc)
  refine ⟨A.c i ∘ s,by rw [Function.comp_apply,hs]; exact (A.c i).right_inv hx,?_⟩
  filter_upwards [(D.c k).open_target.eventually_mem hy,
    ((D.c k).symm.continuousAt hy).eventually (C.op.eventually_mem hv),
    hs'.eventually ((A.c i).open_source.eventually_mem (hs.symm ▸ hp))] with z hz hz' hsz
  have hez : A.π (s z) = (D.c k).symm z :=
    ((A.fibers (C.σ ((D.c k).symm z)) (s z)).mpr ⟨g,rfl⟩).symm.trans (C.projects _ hz')
  refine ⟨(A.c i).map_source hsz,?_,?_,?_⟩
  · simpa only [Function.comp_apply,(A.c i).left_inv hsz,hez] using (D.c k).map_target hz
  · have hm := C.smooth k j i z _ hz ((H.c j).map_source hj) hz' (by
      rw [(H.c j).left_inv hj]; exact hsz)
    have hd : ContDiffAt ℝ ∞ (fun u : M => (u,H.c j g)) z :=
      contDiffAt_id.prodMk contDiffAt_const
    simpa only [Function.comp_def,(H.c j).left_inv hj,s] using hm.comp z hd
  · simp only [principalProjection,Function.comp_apply,(A.c i).left_inv hsz,hez,
      (D.c k).right_inv hz]

/-- Every differential of the principal projection in compatible charts
admits a continuous linear right inverse. -/
theorem Principal.projection_split (pr : Principal A D H)
    (hx : x ∈ (A.c i).target) (hk : A.π ((A.c i).symm x) ∈ (D.c k).source) :
    ∃ T : M →L[ℝ] E, Function.RightInverse T (fderiv ℝ (principalProjection A D i k) x) := by
  obtain ⟨σ,he,hs⟩ := pr.local_projection_section hx hk
  let y := principalProjection A D i k x
  have hi : principalProjection A D i k ∘ σ =ᶠ[𝓝 y] id :=
    hs.mono fun _ h => h.2.2.2
  have hσ := (hs.self_of_nhds.2.2.1.differentiableAt (by simp)).hasFDerivAt
  have hπ : DifferentiableAt ℝ (principalProjection A D i k) (σ y) := by
    rw [show σ y = x from he]
    exact (pr.projection i k x hx hk).differentiableAt (by simp)
  have hh := (hπ.hasFDerivAt.comp y hσ).unique
    ((hasFDerivAt_id (𝕜 := ℝ) y).congr_of_eventuallyEq hi)
  rw [show σ y = x from he] at hh
  exact ⟨fderiv ℝ σ y,fun v => DFunLike.congr_fun hh v⟩

theorem Principal.projection_surjective (pr : Principal A D H)
    (hx : x ∈ (A.c i).target) (hk : A.π ((A.c i).symm x) ∈ (D.c k).source) :
    Function.Surjective (fderiv ℝ (principalProjection A D i k) x) := by
  obtain ⟨_,h⟩ := pr.projection_split hx hk
  exact h.surjective

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
