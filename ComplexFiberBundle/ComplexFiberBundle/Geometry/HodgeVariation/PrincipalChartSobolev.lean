import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalChartDerivative

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
open TensorJet FramedJet CompactJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


open ProductChart

variable {m : ℕ} {κ : Type*} {M : Charts S (Fin 2 → ℝ) κ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set (Fin m → ℂ)} {b : Fin m → ℂ}
    {K : ν → (Fin m → ℂ) × (ℂ × Z) → (Fin m → ℂ) →L[ℝ] (ℂ × Z)}
    {R : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z)}
    {θ : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z}
    (C : Coordinates A H e D) (pr : Principal A M H) (hg : ComplexSemisimple H e)
    (h : HolomorphicPair A F U K R θ)
    (ha : HolomorphicAction F A H U K R θ) (hp : PrincipalHiggs A H e U θ)
    (hb : b ∈ U) (hn : C.Normal P (fixedTensorAt R θ b))


variable (hf : C.UnitFrames) (i : ι) {z : ℂ} (hz : z ∈ (j.e i).target)


open MeasureTheory

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include hg h hb hn in
/-- In the explicit exponential coordinates on a compact frame
domain, every finite Sobolev order gives the very same center velocity
as the tensor readout. The directions in each row range over both
coordinate axes in every possible order. -/
theorem sobolev_chart {W : Set ℂ} [CompactSpace W] (hs : W ⊆ (j.e i).target)
    (l : ((ℂ × Z) × Z) →L[ℝ] ℂ)
    (μ : Measure W) [IsFiniteMeasure μ] (n : ℕ) :
    ∃ V : Set (Base m), b ∈ V ∧ IsOpen V ∧ V ⊆ U ∧
      (∀ t ∈ V, ∀ z ∈ W,
        let j₀ := chartJ C R i b z
        let k := chartJ C R i t z
        let φ := chartForm C θ i b z
        let ξ := chartForm C θ i t z
        let M := logJ j₀ k
        let ψ := logForm j₀ k φ ξ
        UnitDomain C R b i t z ∧ IsUnit (plus j₀ M) ∧ (∀ u, M (j₀ u) = -j₀ (M u)) ∧
        (∀ u, ψ (j₀ u) = Complex.I • ψ u) ∧
        expJ j₀ M = k ∧ expForm j₀ M φ ψ = ξ) ∧
      ∃ Y : Base m → PiLp 2 (fun _ : Index n => Lp ℂ 2 μ),
        (∀ t ∈ V, DifferentiableAt ℝ Y t ∧
          ∀ r, ∀ᵐ z : W ∂μ, Y t r z = spatial (dirs r)
            (fun x => l (coord C R θ b i (t,x))) z.val) ∧
        ∀ v r, ∀ᵐ z : W ∂μ, fderiv ℝ Y b v r z = spatial (dirs r)
          (fun x => l (C.readJ R b v i x,C.readΦ P R θ b v i x)) z.val := by
  have hw : IsCompact W := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨V,hv,ho,ht,hu⟩ := uniform_unit C h hb i hw hs
  refine ⟨V,hv,ho,ht,fun t h₁ z h₂ => ⟨hu t h₁ z h₂,
    coordinates C h hb i (hs h₂) (ht h₁) (hu t h₁ z h₂)⟩,?_⟩
  let f := l ∘ coord C R θ b i
  have hf : ∀ t ∈ V, ∀ z ∈ W, ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f (t,w) := by
    intro t h₁ z h₂
    have ha := open_unit C h hb i (hs h₂) (ht h₁) (hu t h₁ z h₂)
    have hd : ContinuousAt (fun w : ℂ => (t,w)) z := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hd.eventually ha,(j.e i).open_target.eventually_mem (hs h₂)] with w hm hw'
    exact l.contDiff.contDiffAt.comp (t,w) (smooth_coord C h hb i hw' (ht h₁) hm)
  obtain ⟨Y,hy⟩ := hasDeriv_square hf μ (@dirs n) ho
  refine ⟨Y,fun t hm => ⟨(hy t hm).1,(hy t hm).2.1⟩,?_⟩
  intro v r
  filter_upwards [(hy b hv).2.2 v r] with z hz'
  apply hz'.trans
  apply spatial_congr
  filter_upwards [(j.e i).open_target.eventually_mem (hs z.property)] with w hm
  have hj : ∀ u, chartJ C R i b w (chartJ C R i b w u) = -u :=
    fun u => (laws h hb (C.mem i _ hm) u).1
  have hu' : UnitDomain C R b i b w := by
    unfold UnitDomain
    rw [factor_center hj]
    exact isUnit_one
  have hd := (smooth_coord C h hb i hm hb hu').differentiableAt (by simp)
  have hder := DFunLike.congr_fun (l.hasFDerivAt.comp (b,w) hd.hasFDerivAt).fderiv (v,0)
  exact hder.trans (congrArg l (derivative C hg h hb hn i hm v))

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
end
