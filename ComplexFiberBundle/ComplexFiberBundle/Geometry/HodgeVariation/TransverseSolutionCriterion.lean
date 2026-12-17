import ComplexFiberBundle.Geometry.HodgeVariation.OrbitSolutionLift

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A scalar function on a subset in the measured coordinates, given
by a function on the high-regularity transverse solutions. The map L
puts the measured coordinates into the split ambient space. There is
no differentiability requirement on the original function. -/
def Transverse (s : Set E) (g : E → V) : Prop :=
  ∃ (G H N P : Type)
    (_ : NormedAddCommGroup G) (_ : NormedSpace ℂ G) (_ : CompleteSpace G)
    (_ : NormedAddCommGroup H) (_ : NormedSpace ℂ H) (_ : CompleteSpace H)
    (_ : NormedAddCommGroup N) (_ : NormedSpace ℂ N) (_ : CompleteSpace N)
    (_ : NormedAddCommGroup P) (_ : NormedSpace ℂ P) (_ : CompleteSpace P)
    (F : (G × H) × N → N) (F₁ : H × P → P) (j : P →L[ℂ] N)
    (A : G × (H × P) → (G × H) × N)
    (L : E →L[ℂ] (G × H) × N) (t : H × P → V),
    Levels F F₁ j ∧ Action F F₁ j A ∧
    (∀ᶠ y in 𝓝 0, y ∈ s → F (L y) = 0) ∧
    (∀ᶠ p : E × G × (H × P) in 𝓝 0, p.1 ∈ s → F₁ p.2.2 = 0 → L p.1 = A p.2 →
      g p.1 = t p.2.2) ∧ DifferentiableWithinAt ℂ t {x | F₁ x = 0} 0

theorem Transverse.differentiable {s : Set E} {g : E → V}
    (hs : Transverse s g) (h₀ : (0 : E) ∈ s) : DifferentiableWithinAt ℂ g s 0 := by
  obtain ⟨G,H,N,P,ig,mg,cg,ih,mh,ch,in',mn,cn,ip,mp,cp,F,F₁,j,A,L,t,h,a,hl,hf,dt⟩ := hs
  obtain ⟨u,hu,cu,du,he⟩ := orbit_lift h a
  let r := fun y : E => (u (L y)).2
  have hr : HasFDerivAt r (((ContinuousLinearMap.inl ℂ H P).comp
        ((ContinuousLinearMap.snd ℂ G H).comp
        (ContinuousLinearMap.fst ℂ (G × H) N))).comp L) 0 := by
    have d : HasFDerivAt (fun z => (u z).2)
        ((ContinuousLinearMap.inl ℂ H P).comp
          ((ContinuousLinearMap.snd ℂ G H).comp (ContinuousLinearMap.fst ℂ (G × H) N))) (L 0) :=
      by rw [map_zero]; exact du
    exact d.comp 0 L.hasFDerivAt
  have cL : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt,map_zero] using (show ContinuousAt L 0 from L.continuous.continuousAt)
  have ht : Tendsto (fun y : E => (y,u (L y))) (𝓝 0) (𝓝 0) := by
    have hc : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt,hu] using cu
    exact tendsto_id.prodMk_nhds (hc.comp cL)
  have hf' : ∀ᶠ y in 𝓝 0, y ∈ s → g y = t (r y) := by
    filter_upwards [hl,ht.eventually hf,cL.eventually he] with y hy hq he'
    exact fun h₁ => hq h₁ he'.1 (he'.2 (hy h₁))
  have h₁ : ∀ᶠ y in 𝓝 0, r y ∈ {x | F₁ x = 0} :=
    (cL.eventually he).mono fun _ hy => hy.1
  have h₂ : (0 : H × P) = r 0 := by simp [r,hu]
  have dh := dt.hasFDerivWithinAt.comp_hasFDerivAt_of_eq 0 hr h₁ h₂
  apply DifferentiableWithinAt.congr_of_eventuallyEq dh.differentiableAt.differentiableWithinAt
  · filter_upwards [hf'.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy'
    exact hy hy'
  · exact hf'.self_of_nhds h₀

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice
end
