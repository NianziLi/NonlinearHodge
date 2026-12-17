import ComplexFiberBundle.Geometry.HodgeVariation.MarkedSliceCoefficient
noncomputable section
open Filter Set
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

open ComplexFiberBundle.Geometry.HodgeVariation
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open BeltramiEnergy Dirichlet Dirichlet.Parametric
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
    {j : CurveAtlas S κ} {u u₀ : FixedTensor ι E Z} {c : δ → OpenPartialHomeomorph S ℂ}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

variable {M₀ E₀ W₀ : Type*} [NormedAddCommGroup M₀] [NormedSpace ℝ M₀]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [Zero W₀]
    {σ : U → E₀} {r : E₀ → (κ → ℂ → ℂ) × (κ → ℂ → Z) × (κ → ℂ → Z)}

/-- Value of the Higgs form on a local section of the central bundle.
The derivative here is spatial and only involves that fixed section. -/
def CentralForm (W : FramedAtlas A j H u₀) (u : U → FixedTensor ι E Z)
    (form : κ → U × ℂ × ℂ → Z) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∀ᶠ q in 𝓝 ((0:U),z), ∀ d : ℂ,
    ∃ l : ι, W.σ i q.2 ∈ (A.c l).source ∧ form i (q.1,q.2,d) =
      (u q.1).Φ l (A.c l (W.σ i q.2)) (fderiv ℝ (A.c l ∘ W.σ i) q.2 d)

/-- On the level of the central curve the two actual tensors have
the same coefficients up to a pointwise inner automorphism. -/
theorem marked_vertical_reading (pr : Principal B C H) (hg : ComplexSemisimple H e)
    (hj : FramedAtlas.CurveCompatible j C) (W : FramedAtlas A j H u₀)
    {u : U → FixedTensor ι E Z}
    {v : W₀ → Subtype (stablePair B c H e F)}
    (V : ∀ w, FramedAtlas B j H (v w).val)
    (M : SliceMotion j U) (K : Family M₀ j) (π : U → M₀) (w : U → W₀)
    (hl : ∀ᶠ y in 𝓝 0, π y = π 0 → ∃ a : S ≃ₜ S, M.α y = a.symm ∧
      Labels a A (u y) (Quot.mk _ (v (w y)))) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    ∀ {J : W₀ → AdjointFrames j Z} (P : ∀ w, HiggsData (J w)) (R : SliceValues (P 0) σ r),
      (∀ b, (P b).H.a = (V b).table) → CentralForm W u R.form →
      (∀ i z, z ∈ (j.e i).target → ∀ᶠ x in 𝓝 0,
        R.base i (x,M.localMap i (x,z),M.spatial i (x,z) 1) =
        M.spatial i (x,z) (structureAt (higgsFactor * (K.m (π x - π 0)).v i z) 1)) →
      ∀ i z, z ∈ (j.e i).target → ∀ᶠ y in 𝓝 0, π y = π 0 →
        R.intertwines M i y z ∧ ∃ T : Z ≃ₗ[ℂ] Z, (∀ p q, T ⁅p,q⁆ = ⁅T p,T q⁆) ∧
          R.pulled M i y z = T ((P (w y)).H.a i z) := by
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  intro J P R hP hf hb i z hz
  have htp : Tendsto (fun y : U => (y,z)) (𝓝 0) (𝓝 (0,z)) :=
    (show Continuous (fun y : U => (y,z)) from by fun_prop).continuousAt
  have hc : ContDiffAt ℝ 1 (M.localMap i) (0,z) := (M.sm i z hz).of_le (by simp)
  have ht : Tendsto (fun y : U => M.localMap i (y,z)) (𝓝 0) (𝓝 z) := by
    have he := hc.continuousAt.tendsto.comp htp
    rw [M.base i z hz] at he
    exact he
  have hs₀ : M.α 0 ((j.e i).symm z) ∈ (j.e i).source := by
    rw [M.init]
    exact (j.e i).map_target hz
  filter_upwards [hl, R.intertwines_of_base_reading M K π hb i z hz,
    htp.eventually (hc.eventually (by simp)),
    (M.cont _).eventually ((j.e i).open_source.eventually_mem hs₀),
    (tendsto_id.prodMk_nhds ht).eventually (hf i z hz)] with y hlabel hbase hd hs hform
  intro he
  obtain ⟨a,ha,hla⟩ := hlabel he
  obtain ⟨l,hp,heq⟩ := hform (M.spatial i (y,z) 1)
  refine ⟨hbase he,?_⟩
  obtain ⟨T,hT,hval⟩ := coefficient_of_label pr hg hj (v (w y)) rfl (V (w y)) W M
    ha hla hz hs (hd.differentiableAt (by simp)) hp
  refine ⟨T,hT,?_⟩
  rw [hP,(V _).table_eq hz]
  exact heq.trans hval

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
