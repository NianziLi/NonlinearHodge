import ComplexFiberBundle.Geometry.HodgeVariation.InjectiveDerivative

noncomputable section
open Set Filter Module
open scoped Topology ContDiff Classical
open ComplexFiberBundle.Analysis.ComplexAnalysis
open ComplexFiberBundle.Analysis.ComplexAnalysis.RegularInjection

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

variable {ι : Type*} [Finite ι]

/-- Exclude nonidentity maps with rank-one displacement. -/
def NoReflection (A : E →L[ℂ] E) : Prop :=
  ∀ x, A x - x ≠ 0 → ∃ y, A y - y ∉ Submodule.span ℂ {A x - x}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem NoReflection.transport {A : E →L[ℂ] E} {B : F →ₗ[ℂ] F} (e : E ≃ₗ[ℂ] F)
    (he : ∀ x, e (A x) = B (e x))
    (hb : ∀ x, B x - x ≠ 0 → ∃ y, B y - y ∉ Submodule.span ℂ {B x - x}) :
    NoReflection A := by
  intro x hx
  have hne : B (e x) - e x ≠ 0 := by
    rw [← he,← map_sub]
    exact (map_ne_zero_iff e e.injective).mpr hx
  obtain ⟨y,hy⟩ := hb (e x) hne
  obtain ⟨z,rfl⟩ := e.surjective y
  refine ⟨z,?_⟩
  intro h
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
  apply hy
  exact Submodule.mem_span_singleton.mpr ⟨a,by
    simpa only [map_smul,map_sub,he] using congrArg e ha⟩

theorem avoid (K : ι → Submodule ℂ E) (h : ∀ i, K i ≠ ⊤) :
    ∃ x, ∀ i, x ∉ K i := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hd (i : ι) : Dense (↑(K i) : Set E)ᶜ := by
    have he : interior (K i : Set E) = ∅ := by
      by_contra hm
      exact h i ((K i).eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr hm))
    rw [dense_iff_closure_eq,closure_compl,he,compl_empty]
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen
    (fun i => (K i).isClosed_of_finiteDimensional.isOpen_compl) hd).nonempty
  exact ⟨x,mem_iInter.mp hx⟩

/-- A single complex two-plane on which each of the displacement maps
is injective. In particular no nontrivial linearized stabilizer element
fixes a nonzero vector in the plane. -/
theorem common_plane (A : ι → E →L[ℂ] E)
    (hne : ∀ i, A i ≠ 0)
    (hr : ∀ i x, A i x ≠ 0 → ∃ y, A i y ∉ Submodule.span ℂ {A i x}) :
    ∃ L : (ℂ × ℂ) →L[ℂ] E, ∀ i, Function.Injective ((A i).comp L) := by
  obtain ⟨x,hx⟩ := avoid (fun i => LinearMap.ker (A i).toLinearMap) (by
    intro i hi
    apply hne i
    ext z
    have hz : z ∈ LinearMap.ker (A i).toLinearMap := by rw [hi]; trivial
    exact hz)
  have hnx (i) : A i x ≠ 0 := hx i
  let K i := (Submodule.span ℂ {A i x}).comap (A i).toLinearMap
  obtain ⟨y,hy⟩ := avoid K (by
    intro i hi
    obtain ⟨z,hz⟩ := hr i x (hnx i)
    exact hz (show z ∈ K i from by rw [hi]; trivial))
  let L := (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight x +
    (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight y
  refine ⟨L,fun i => ?_⟩
  have hz (p : ℂ × ℂ) (hp : (A i).comp L p = 0) : p = 0 := by
    change A i (p.1 • x + p.2 • y) = 0 at hp
    rw [map_add,map_smul,map_smul] at hp
    have hb : p.2 = 0 := by
      by_contra hh
      apply hy i
      apply Submodule.mem_span_singleton.mpr
      refine ⟨p.2⁻¹ * -p.1,?_⟩
      change _ = A i y
      rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right hp,inv_smul_smul₀ hh]
    rw [hb,zero_smul,add_zero] at hp
    exact Prod.ext ((smul_eq_zero.mp hp).resolve_right (hnx i)) hb
  intro u v he
  exact sub_eq_zero.mp (hz _ (by rw [map_sub,he,sub_self]))

/-- An injective differential need not be square. Project onto its image
coordinates and apply the inverse function theorem there. -/
theorem local_injection {f : E → F} {x : E} (ha : AnalyticAt ℂ f x)
    (hi : Function.Injective (fderiv ℂ f x)) :
    ∃ U ∈ 𝓝 x, InjOn f U := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let L := fderiv ℂ f x
  obtain ⟨p,hp⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let Q := p.toContinuousLinearMap
  have hh : HasStrictFDerivAt (Q ∘ f) (ContinuousLinearEquiv.refl ℂ E).toContinuousLinearMap x := by
    have he : Q.comp (fderiv ℂ f x) = (ContinuousLinearEquiv.refl ℂ E).toContinuousLinearMap := by
      ext z
      exact DFunLike.congr_fun hp z
    rw [← he]
    exact Q.hasStrictFDerivAt.comp x ha.hasStrictFDerivAt
  let e := hh.toOpenPartialHomeomorph (Q ∘ f)
  refine ⟨e.source,e.open_source.mem_nhds hh.mem_toOpenPartialHomeomorph_source,?_⟩
  intro y hy z hz he
  exact e.injOn hy hz (congrArg Q he)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
end
