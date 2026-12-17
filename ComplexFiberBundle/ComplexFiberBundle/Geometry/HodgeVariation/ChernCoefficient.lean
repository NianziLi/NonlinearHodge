import ComplexFiberBundle.Geometry.HodgeVariation.ChernMatrix

noncomputable section
open Set Filter
open scoped ContDiff Topology ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S G κ η Z : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}
  {j : CurveAtlas S κ}

open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open LieAlgebra
variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] {f : ℂ → G} {z : ℂ}
open ProductChart

/-- Differentiate the moving adjoint on a constant section, using the
compact frame to move the argument and then subtracting its derivative. -/
theorem dagger_velocity (hg : ComplexSemisimple H e) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    ∀ {J : AdjointFrames j Z} (P : HiggsData J) (c : κ → ℂ → G),
      (∀ i z, z ∈ (j.e i).target → Into H (c i) z) →
      (∀ i z, z ∈ (j.e i).target → ∀ v, P.reduction.frame i z v = adjointAt H e (c i z) v) →
      ∀ i z, z ∈ (j.e i).target → ∀ y : Z,
        DifferentiableAt ℝ (fun x => P.dag i x y) z ∧
        ∀ d, fderiv ℝ (fun x => P.dag i x y) z d =
          ⁅rightVelocity H e (c i) z d,P.dag i z y⁆ -
          P.dag i z ⁅rightVelocity H e (c i) z d,y⁆ := by
  let := hg.chartRing
  let := hg.chartAlgebra
  intro J P c hc hr i z hz y
  obtain ⟨A,hA,hrep⟩ := smooth_chern_matrix hg P i z hz
  let a := (P.reduction.frame i z).symm y
  let b := -P.reduction.cartan a
  let f := fun x => adjointAt H e (c i x) a
  let g := fun x => adjointAt H e (c i x) b
  have hf : f z = y := (hr i z hz a).symm.trans (LinearEquiv.apply_symm_apply _ _)
  have he : ∀ᶠ x in 𝓝 z, A x (f x) = g x := by
    filter_upwards [(j.e i).open_target.mem_nhds hz] with x hx
    unfold f g
    rw [hrep,← hr i x hx a,← hr i x hx b]
    change P.reduction.frame i x
      (-P.reduction.cartan ((P.reduction.frame i x).symm (P.reduction.frame i x a))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hg' : g z = P.dag i z y := by
    rw [← he.self_of_nhds,hf,hrep]
  rw [show (fun x => P.dag i x y) = (fun x => A x y) from
    funext fun x => (hrep x y).symm]
  refine ⟨(hA.clm_apply contDiffAt_const).differentiableAt (by simp),?_⟩
  intro d
  obtain ⟨hdf,hf'⟩ := adjoint_real_velocity hg (hc i z hz) a
  have hg'' := (adjoint_real_velocity hg (hc i z hz) b).2 d
  have h := derivative_fixed_vector (u := f) (v := g)
    (hA.differentiableAt (by simp)) hdf he d
  rw [hf,hg'',hf' d,hrep,show adjointAt H e (c i z) a = y from hf,
    show adjointAt H e (c i z) b = P.dag i z y from hg'] at h
  exact h

section Algebra
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L}

private theorem dagger_coefficient (P : HiggsData J) (i : κ) (z : ℂ)
    (hz : z ∈ (j.e i).target) (y u v : L) :
    P.dag i z ⁅-u - P.dag i z v,y⁆ = -P.dag i z ⁅u,y⁆ + ⁅v,P.dag i z y⁆ := by
  rw [sub_lie,neg_lie,map_sub,map_neg,dag_bracket P i z hz (P.dag i z v),
    dag_square, ← lie_skew v (P.dag i z y),sub_eq_add_neg]

private theorem dagger_wirtinger (P : HiggsData J) (i : κ) (z : ℂ)
    (hz : z ∈ (j.e i).target) (y a b : L) (l : L →ₗ[ℂ] ℂ) :
    l (P.dag i z ⁅-((2:ℂ)⁻¹ • (a - Complex.I • b)) -
      P.dag i z ((2:ℂ)⁻¹ • (a + Complex.I • b)),y⁆) =
      (2:ℂ)⁻¹ * (l (⁅a,P.dag i z y⁆ - P.dag i z ⁅a,y⁆) +
        Complex.I * l (⁅b,P.dag i z y⁆ - P.dag i z ⁅b,y⁆)) := by
  rw [dagger_coefficient P i z hz]
  simp only [smul_lie,sub_lie,add_lie,map_smulₛₗ,RingHom.id_apply,map_sub,map_add,map_neg,
    map_inv₀,map_ofNat,Complex.conj_I,smul_eq_mul]
  ring

end Algebra

/-- Metric compatibility of the connection in the holomorphic frame.
The first slot of the logarithmic derivative contributes with negative
sign, as does the adjoint of its antiholomorphic slot. -/
theorem chernCoefficient_metric (hg : ComplexSemisimple H e) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    ∀ {J : AdjointFrames j Z} (P : HiggsData J) (c : κ → ℂ → G),
      (∀ i z, z ∈ (j.e i).target → Into H (c i) z) →
      (∀ i z, z ∈ (j.e i).target → ∀ v, P.reduction.frame i z v = adjointAt H e (c i z) v) →
      ∀ i z, z ∈ (j.e i).target → ∀ y : Z,
        ChernAt P i (fun _ => y) z ⁅chernCoefficient P H e c i z,y⁆ := by
  let := hg.chartRing
  let := hg.chartAlgebra
  intro J P c hc hr i z hz y
  obtain ⟨hd,he⟩ := dagger_velocity hg P c hc hr i z hz y
  intro l
  have hh := (l.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp z hd.hasFDerivAt
  refine ⟨_,hh,?_⟩
  change l (fderiv ℝ (fun x => P.dag i x y) z Complex.I) =
    Complex.I * (l (fderiv ℝ (fun x => P.dag i x y) z 1) -
      2 * l (P.dag i z ⁅chernCoefficient P H e c i z,y⁆))
  rw [he,he,chernCoefficient_on P H e c i z hz,rightOne,rightBar,dagger_wirtinger P i z hz]
  generalize l (⁅rightVelocity H e (c i) z 1,P.dag i z y⁆ -
    P.dag i z ⁅rightVelocity H e (c i) z 1,y⁆) = a
  generalize l (⁅rightVelocity H e (c i) z Complex.I,P.dag i z y⁆ -
    P.dag i z ⁅rightVelocity H e (c i) z Complex.I,y⁆) = b
  linear_combination b * Complex.I_sq

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
