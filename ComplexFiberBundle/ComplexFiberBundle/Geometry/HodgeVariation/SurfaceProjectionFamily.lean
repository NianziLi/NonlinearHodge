import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalProjectedFamily
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedManifoldBase

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas OrbitDefect

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S W : Type*}

/-- Write the same endomorphisms in the real plane charts of the marked surface. -/
def planeFamily (j : S → W × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))
    (s : S) (p : W × Plane) : Plane →L[ℝ] Plane :=
  axes.symm.toContinuousLinearMap.comp ((j s (p.1,axes p.2)).comp axes.toContinuousLinearMap)

theorem planeFamily_axes (j : S → W × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))
    (s : S) (p : W × Plane) (v : Plane) :
    axes (planeFamily j s p v) = j s (p.1,axes p.2) (axes v) :=
  axes.apply_symm_apply _

variable [NormedAddCommGroup W] [NormedSpace ℂ W] [TopologicalSpace S] [ChartedSpace ℂ S] {U : Set W}
    {j : S → W × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)}

/-- The smooth and parameter-holomorphic projected family in the real plane
coordinates used by the surface integrability theorem. -/
theorem planeFamily_regular (a : ComplexAtlas S) (hU : IsOpen U)
    (hJ : ∀ s, ContDiffOn ℝ ∞ (j s) (U ×ˢ ((surfaceAtlas a).c s).target))
    (hB : ∀ s, ∀ p ∈ U ×ˢ ((surfaceAtlas a).c s).target, ∀ b v,
      fderiv ℝ (fun t => j s (t,p.2)) p.1 (Complex.I • b) v =
        j s p (fderiv ℝ (fun t => j s (t,p.2)) p.1 b v)) :
    let _ := smoothCharts S
    (∀ s, ContDiffOn ℝ ∞ (planeFamily j s) (U ×ˢ (chartAt Plane s).target)) ∧
    (∀ s, ∀ p ∈ U ×ˢ (chartAt Plane s).target, ∀ b w,
      fderiv ℝ (fun t => planeFamily j s (t,p.2)) p.1 (Complex.I • b) w =
        planeFamily j s p (fderiv ℝ (fun t => planeFamily j s (t,p.2)) p.1 b w)) := by
  let _ := smoothCharts S
  have hmem (s : S) (p : W × Plane) (hp : p ∈ U ×ˢ (chartAt Plane s).target) :
      (p.1, axes p.2) ∈ U ×ˢ ((surfaceAtlas a).c s).target := by
    refine ⟨hp.1,?_⟩
    change axes.symm (axes p.2) ∈ (chartAt Plane s).target
    rw [axes.symm_apply_apply]
    exact hp.2
  have hsq (s : S) (p : W × Plane) (hp : p ∈ U ×ˢ (chartAt Plane s).target) :
      ContDiffAt ℝ ∞ (j s) (p.1,axes p.2) :=
    (hJ s).contDiffAt ((hU.prod ((surfaceAtlas a).c s).open_target).mem_nhds (hmem s p hp))
  have hs (s : S) (p : W × Plane) (hp : p ∈ U ×ˢ (chartAt Plane s).target) :
      ContDiffAt ℝ ∞ (planeFamily j s) p := by
    have h : ContDiffAt ℝ ∞ (fun q : W × Plane => (q.1,axes q.2)) p :=
      contDiffAt_fst.prodMk (axes.contDiff.contDiffAt.comp p contDiffAt_snd)
    exact contDiffAt_const.clm_comp (((hsq s p hp).comp p h).clm_comp contDiffAt_const)
  refine ⟨fun s p hp => (hs s p hp).contDiffWithinAt,?_⟩
  intro s p hp
  apply projected_parameter_rate (J := fun t => j s (t,axes p.2))
    (j := fun t => planeFamily j s (t,p.2)) (L := axes.symm.toContinuousLinearMap)
    axes.symm.surjective _ _ _ (hB s _ (hmem s p hp))
  · exact ((hsq s p hp).differentiableAt (by simp)).comp (f := fun t => (t,axes p.2)) p.1
      (differentiableAt_id.prodMk (differentiableAt_const _))
  · exact ((hs s p hp).differentiableAt (by simp)).comp (f := fun t => (t,p.2)) p.1
      (differentiableAt_id.prodMk (differentiableAt_const _))
  · exact Eventually.of_forall fun t v => by
      change axes.symm (j s (t,axes p.2) v) =
        axes.symm (j s (t,axes p.2) (axes (axes.symm v)))
      rw [axes.apply_symm_apply]

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {P G ι η : Type*}
    [TopologicalSpace P] [Group G] [TopologicalSpace G]
    {A : Atlas P E S G ι} {H : Charts G L η} {J : ι → W × E → E →L[ℝ] E}

/-- Descent in the real atlas of a marked surface with its original
complex atlas fixed as reference. -/
theorem principal_planeFamily (a : ComplexAtlas S) (pr : Principal A (surfaceAtlas a) H)
    (hU : IsOpen U)
    (hJ : ∀ i, ContDiffOn ℝ ∞ (J i) (U ×ˢ (A.c i).target))
    (hB : ∀ i, ∀ p ∈ U ×ˢ (A.c i).target, ∀ b v,
      fderiv ℝ (fun t => J i (t,p.2)) p.1 (Complex.I • b) v =
        J i p (fderiv ℝ (fun t => J i (t,p.2)) p.1 b v))
    (hπ : ∀ t ∈ U, ∀ i k x, x ∈ (A.c i).target →
      A.π ((A.c i).symm x) ∈ ((surfaceAtlas a).c k).source → ∀ v,
      fderiv ℝ (principalProjection A (surfaceAtlas a) i k) x (J i (t,x) v) =
        j k (t,principalProjection A (surfaceAtlas a) i k x)
          (fderiv ℝ (principalProjection A (surfaceAtlas a) i k) x v)) :
    let _ := smoothCharts S
    (∀ s, ContDiffOn ℝ ∞ (planeFamily j s) (U ×ˢ (chartAt Plane s).target)) ∧
    (∀ s, ∀ p ∈ U ×ˢ (chartAt Plane s).target, ∀ b w,
      fderiv ℝ (fun t => planeFamily j s (t,p.2)) p.1 (Complex.I • b) w =
        planeFamily j s p (fderiv ℝ (fun t => planeFamily j s (t,p.2)) p.1 b w)) := by
  obtain ⟨hs,hr⟩ := pr.projected_family hU hJ hB hπ
  exact planeFamily_regular a hU hs hr

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
