import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalHiggsComparison
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameVelocities
import ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage

/-! Adjoint transitions and their right logarithmic derivatives in the given
holomorphic frames of a fixed principal Higgs pair. -/

noncomputable section
open Set Filter
open scoped Topology
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {P E S G ι κ κ₀ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) κ₀}
  {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}

variable (U : FramedAtlas A j H u) (pr : Principal A D H)

/-- The right logarithmic derivative of the transition from frame k to frame i,
in the identity chart of the structure group. -/
def principalDelta (e : η) (i k : κ) (x : S) : Z :=
  deriv (fun z => H.c e (U.ratio pr i (U.sectionAt k ((j.e i).symm z)) *
    (U.ratio pr i (U.sectionAt k x))⁻¹)) (j.e i x)

theorem ratio_cocycle (i k m : κ) (x : S)
    (hk : x ∈ (j.e k).source) (hm : x ∈ (j.e m).source) :
    U.ratio pr i (U.sectionAt k x) * U.ratio pr k (U.sectionAt m x) =
      U.ratio pr i (U.sectionAt m x) := by
  unfold ratio
  rw [U.projects k x hk,U.projects m x hm,mul_assoc,mul_inv_cancel_left]

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

theorem adjoint_hasDeriv (hc : ComplexSemisimple H e) (i k : κ) (x : S)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) (y : Z) (l : Z →ₗ[ℂ] ℂ) :
    HasDerivAt (fun z => l (adjointAt H e (U.ratio pr i (U.sectionAt k ((j.e i).symm z))) y))
      (l (tangentBracket H e (U.principalDelta pr e i k x)
        (adjointAt H e (U.ratio pr i (U.sectionAt k x)) y))) (j.e i x) := by
  let f := fun z => U.ratio pr i (U.sectionAt k ((j.e i).symm z))
  let t := j.e i x
  have hf : GroupAt H f t := U.ratio_hol pr i k x hi hk
  have ha : RightArc H e f t := by
    refine ⟨hf.1,?_⟩
    have h := hf.mul (GroupAt.const H (f t)⁻¹ t) hc
    exact h.2 e (by simpa only [mul_inv_cancel] using hc.identityChart)
  have ht : f t = U.ratio pr i (U.sectionAt k x) := by
    dsimp only [f,t]
    rw [(j.e i).left_inv hi]
  have hd : rightSpeed H e f t = U.principalDelta pr e i k x := by
    unfold rightSpeed rightChart
    rw [ht]
    rfl
  have hv := ha.adjoint_velocity hc (v := fun _ => y) (differentiableAt_const y)
  rw [hd,ht,deriv_const,map_zero,add_zero] at hv
  exact l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hv

/-- The transitions on the actual adjoint bundle, using no auxiliary choice of basis. -/
def asAdjoint (hc : ComplexSemisimple H e) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    AdjointFrames j Z := by
  letI := hc.chartRing
  letI := hc.chartAlgebra
  refine ⟨fun i k x => hc.adjointEquiv (U.ratio pr i (U.sectionAt k x)),?_,?_,?_,?_⟩
  · intro i x hi v
    change adjointAt H e (U.ratio pr i (U.sectionAt i x)) v = v
    rw [U.ratio_eq pr hi (pr.unit _).symm,hc.adjoint_unit]
    rfl
  · intro i k m x _ hk hm v
    change adjointAt H e (U.ratio pr i (U.sectionAt k x))
      (adjointAt H e (U.ratio pr k (U.sectionAt m x)) v) =
        adjointAt H e (U.ratio pr i (U.sectionAt m x)) v
    rw [← ContinuousLinearMap.comp_apply,← hc.adjoint_product,U.ratio_cocycle pr i k m x hk hm]
  · intro i k x _ _ v w
    exact hc.adjoint_bracket _ v w
  · intro i k x hi hk v l
    exact (U.adjoint_hasDeriv pr hc i k x hi hk v l).differentiableAt

/-- The principal first jet satisfies the infinitesimal bracket law. -/
def asJet (hc : ComplexSemisimple H e) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    PrincipalJet (U.asAdjoint pr hc) := by
  letI := hc.chartRing
  letI := hc.chartAlgebra
  exact ⟨U.principalDelta pr e,U.adjoint_hasDeriv pr hc⟩

/-- The coefficients are the original ones, extended by zero outside the chart. -/
def asHiggs (hc : ComplexSemisimple H e) (hu : fixedPair A H e F u) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    HiggsField (U.asAdjoint pr hc) := by
  letI := hc.chartRing
  letI := hc.chartAlgebra
  exact ⟨U.table,fun i z hz => by simp [table,hz],U.table_hol,U.table_glue pr hc hu⟩

theorem principalAdjointFrames (hc : ComplexSemisimple H e) (hu : fixedPair A H e F u) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    ∃ (J : AdjointFrames j Z) (Δ : PrincipalJet J) (Φ : HiggsField J),
      (∀ i k x v, J.g i k x v = adjointAt H e (U.ratio pr i (U.sectionAt k x)) v) ∧
      (∀ i k x, Δ.delta i k x = deriv (fun z =>
        H.c e (U.ratio pr i (U.sectionAt k ((j.e i).symm z)) *
          (U.ratio pr i (U.sectionAt k x))⁻¹)) (j.e i x)) ∧
      Φ.a = U.table := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  exact ⟨U.asAdjoint pr hc,U.asJet pr hc,U.asHiggs pr hc hu,
    fun _ _ _ _ => rfl,fun _ _ _ => rfl,rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
