import ComplexFiberBundle.Geometry.HodgeVariation.SubgroupAdjointCharacter

noncomputable section

open Filter Set Topology
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}


variable [FiniteDimensional ℂ Z]

theorem GroupAt.adjoint {g : ℂ → G} {x : ℂ} (hg : GroupAt H g x)
    (h : ComplexSemisimple H e) :
    DifferentiableAt ℂ (fun z => adjointAt H e (g z)) x := by
  obtain ⟨j,hj⟩ := H.cover (g x)
  have hd := (h.adjoint_hol j _ ((H.c j).map_source hj)).comp x (hg.2 j hj)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hg.1 ((H.c j).open_source.mem_nhds hj)] with z hz
  simp only [Function.comp_apply,(H.c j).left_inv hz]

/-- Holomorphicity of the determinant on a fixed invariant subspace.
No smooth subgroup structure is needed. -/
theorem restricted_determinant {W : Submodule ℂ Z}
    {D : ℂ → Module.End ℂ W} {A : ℂ → Z →L[ℂ] Z} {x : ℂ}
    (hd : DifferentiableAt ℂ A x)
    (he : ∀ z v, (D z v : Z) = A z (v : Z)) :
    DifferentiableAt ℂ (fun z => LinearMap.det (D z)) x := by
  let b := Module.finBasis ℂ W
  obtain ⟨P,hP⟩ := W.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  have ent (i j : Fin (Module.finrank ℂ W)) :
      DifferentiableAt ℂ (fun z => LinearMap.toMatrix b b (D z) i j) x := by
    let f := ((b.coord i).comp P).toContinuousLinearMap
    apply (f.differentiableAt.comp x (hd.clm_apply (differentiableAt_const (b j : Z)))).congr_of_eventuallyEq
    filter_upwards with z
    rw [LinearMap.toMatrix_apply, Function.comp_apply,← he]
    change b.repr (D z (b j)) i = b.repr (P (W.subtype (D z (b j)))) i
    rw [show P (W.subtype (D z (b j))) = D z (b j) from LinearMap.congr_fun hP _]
  simp only [← LinearMap.det_toMatrix b,Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  exact (differentiableAt_const _).mul (DifferentiableAt.fun_finsetProd (fun i _ => ent (σ i) i))

/-- The character of the adjoint subgroup determinant is holomorphic
along every group-valued holomorphic curve with values in the subgroup. -/
theorem ParabolicDeterminant.hol (h : ComplexSemisimple H e)
    {L : Subgroup G} {χ : L →* Units ℂ} (hχ : ParabolicDeterminant H e L χ)
    {g : ℂ → L} {x : ℂ} (hg : GroupAt H (fun z => (g z : G)) x) :
    DifferentiableAt ℂ (fun z => (χ (g z) : ℂ)) x := by
  choose D he hd using hχ
  simp only [← hd]
  exact restricted_determinant (D := fun z => D (g z)) (hg.adjoint h) (fun z => he (g z))


end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
