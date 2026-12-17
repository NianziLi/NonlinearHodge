import ComplexFiberBundle.Geometry.HodgeVariation.MovingFrameWirtinger
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

noncomputable section
open Filter Set
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
open Dirichlet.Parametric BeltramiEnergy
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S G ι κ η α Z F Q D ν δ U : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace Q] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : Atlas P E S G ι} {B : Atlas Q D S G ν}
    {C : Charts S (Fin 2 → ℝ) α} {H : Charts G Z η} {e : η}
    {j : CurveAtlas S κ} {u u₀ : FixedTensor ι E Z}
    {j' : CurveAtlas S δ} {v : FixedTensor ν D Z}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

omit [FiniteDimensional ℂ Z] in
/-- The same multiplier which identifies the Higgs forms identifies
their compact adjoints. The compact frames can be chosen independently
at each point of the underlying principal bundle. -/
theorem moving_dagger_value (pr : Principal B C H) (hg : ComplexSemisimple H e)
    {f : P ≃ₜ Q} (hr : ∀ p r, f (A.R r p) = B.R r (f p))
    {p : P} {q : Q} {g : G} (hgq : f p = B.R g q)
    {R₀ : Set Q} {θ τ τ' : Z → Z}
    (hτ : ∃ r : G, f (A.R r p) ∈ R₀ ∧ ∀ v,
      τ v = adjointAt H e r (θ (adjointAt H e r⁻¹ v)))
    (hτ' : ∀ h : G, B.R h q ∈ R₀ → ∀ v,
      τ' v = adjointAt H e h (θ (adjointAt H e h⁻¹ v))) (v : Z) :
    τ (adjointAt H e g⁻¹ v) = adjointAt H e g⁻¹ (τ' v) := by
  obtain ⟨r,hr₀,hval⟩ := hτ
  rw [hr,hgq,pr.act] at hr₀
  rw [hval,hτ' (g*r) hr₀,mul_inv_rev,hg.adjoint_product g r,hg.adjoint_product r⁻¹ g⁻¹,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hg.adjoint_inverse]

variable {M E₀ : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {σ : U → E₀} {r : E₀ → (κ → ℂ → ℂ) × (κ → ℂ → Z) × (κ → ℂ → Z)}

/-- Both moving coefficients are read in a single Lie frame, using
the same set of points of the harmonic reduction for both compact
adjoints. No smooth gauge for the marked classifying map is required. -/
theorem moving_signed_fields (pr : Principal B C H) (hg : ComplexSemisimple H e)
    (hj : FramedAtlas.CurveCompatible j' C) (hv : fixedPair B H e F v)
    (V : FramedAtlas B j' H v) (W : FramedAtlas A j H u₀)
    (m : SliceMotion j U) {y : U} {a : S ≃ₜ S} {f : P ≃ₜ Q}
    (hf : ∀ p, B.π (f p) = a (A.π p)) (ht : Isom.tensor A B u v f)
    {i : κ} {k : δ} {z : ℂ} {ζ : ℂ → ℂ}
    (he : ζ =ᶠ[𝓝 z] fun w => j'.e k (a ((j.e i).symm (m.localMap i (y,w)))))
    (hζ : DifferentiableAt ℝ ζ z)
    (hy : m.localMap i (y,z) ∈ (j.e i).target) (hz : ζ z ∈ (j'.e k).target)
    (hm : DifferentiableAt ℝ (m.localMap i) (y,z))
    (ha : a ((j.e i).symm (m.localMap i (y,z))) ∈ (j'.e k).source)
    (hr : ∀ p r, f (A.R r p) = B.R r (f p))
    (F₀ : Family M j) (π : U → M)
    (τ : U → κ → ℂ → Z →ₛₗ[starRingEnd ℂ] Z)
    (R₀ : Set Q) (θ : Z → Z)
    (hτ : ∃ r : G, f (A.R r (W.σ i (m.localMap i (y,z)))) ∈ R₀ ∧
      ∀ v, τ y i (m.localMap i (y,z)) v =
        adjointAt H e r (θ (adjointAt H e r⁻¹ v))) :
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ {J : AdjointFrames j Z} {J' : AdjointFrames j' Z}
      {P₀ : HiggsData J} {P' : HiggsData J'} (R : SliceValues P₀ σ r),
      (∀ d : ℂ, ∃ l, W.σ i (m.localMap i (y,z)) ∈ (A.c l).source ∧
        R.form i (y,m.localMap i (y,z),d) =
          u.Φ l (A.c l (W.σ i (m.localMap i (y,z))))
            (fderiv ℝ (A.c l ∘ W.σ i) (m.localMap i (y,z)) d)) →
      P'.H.a k (ζ z) = V.φ k (ζ z) →
      (∀ h : G, B.R h (V.σ k (ζ z)) ∈ R₀ → ∀ v, P'.dag k (ζ z) v =
        adjointAt H e h (θ (adjointAt H e h⁻¹ v))) →
      let a₀ := ctwField R m F₀ π y i z
      let b₀ := ctwAdjoint (L:=Z) m τ y i z a₀
      let μ := fun w => higgsFactor * (F₀.m (π y - π 0)).v i w
      let q := movingDz ζ μ z • P'.H.a k (ζ z)
      ∃ T : Z ≃ₗ[ℂ] Z, (∀ v w, T ⁅v,w⁆ = ⁅T v,T w⁆) ∧
        a₀ = T q ∧ b₀ = T (P'.dag k (ζ z) q) ∧
        ∀ w, ctwAdjoint (L:=Z) m τ y i z (T w) = T (P'.dag k (ζ z) w) := by
  intro inst₁ inst₂ J J' P₀ P' R hR hP hτ' a₀ b₀ μ q
  let x := m.localMap i (y,z)
  have hbase : B.π (V.σ k (ζ z)) = B.π (f (W.σ i x)) := by
    rw [hf,(W.frame i x hy).1.2.1,(V.frame k (ζ z) hz).1.2.1,he.self_of_nhds]
    exact (j'.e k).left_inv ha
  obtain ⟨g,hg'⟩ := (B.fibers _ _).mp hbase
  have hframe : f (W.σ i x) = B.R g (V.σ k (ζ z)) := hg'.symm
  obtain ⟨l,hl,hform⟩ := hR (m.spatial i (y,z) (backward (μ z) 1))
  have ht' := moving_axis_value pr hg hj hv V W m hf ht he hζ hy hz hm hframe hl
    (backward (μ z) 1)
  have eq : a₀ = adjointAt H e g⁻¹ q := by
    refine hform.trans (ht'.trans ?_)
    dsimp only [q,movingDz]
    rw [hP,map_smul]
  have hd := moving_dagger_value pr hg hr hframe (R₀:=R₀) (θ:=θ) (τ:=τ y i x)
    (τ':=P'.dag k (ζ z)) hτ hτ'
  refine ⟨hg.adjointEquiv g⁻¹,hg.adjoint_bracket _,eq,?_,hd⟩
  change τ y i x a₀ = adjointAt H e g⁻¹ (P'.dag k (ζ z) q)
  rw [eq]
  exact hd q

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
