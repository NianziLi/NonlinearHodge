import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalChartFields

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


omit [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include hg h hb hn hz in
theorem forced_term (v : Base m) :
    let k := chartJ C R i b z
    let φ := chartForm C θ i b z
    let d := variation (R (C.idx i)) b v (axis H e z)
    (2 : ℝ)⁻¹ • φ (d (k (1,0))) = C.correction P R b v i z := by
  intro k φ d
  have hx := C.mem i z hz
  have hm : d (k (1,0)) = -k (d (1,0)) :=
    (linearized_type h hb hx v (1,0)).1
  have ht (u) : φ (k u) = Complex.I • φ u := (laws h hb hx u).2
  have he : φ (d (1,0)) = (d (1,0)).1 • C.coefficient P i z := by
    have hy := (hn.form i z hz).self_of_nhds (d (1,0))
    simp only [axis,(H.c e).left_inv hg.identityChart,inv_one,hg.adjoint_unit] at hy
    exact hy
  rw [hm,map_neg,ht,he,← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,
    ← neg_smul,smul_comm (-Complex.I) (d (1,0)).1,
    smul_comm ((2 : ℂ)⁻¹) (d (1,0)).1,smul_smul ((2 : ℂ)⁻¹)]
  have hc : (2 : ℂ)⁻¹ * (-Complex.I) = (2 * Complex.I)⁻¹ := by
    rw [mul_inv,Complex.inv_I]
  rw [hc]
  rfl

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include hg h hb hn hz in
theorem derivative (v : Base m) :
    parameter (coord C R θ b i) b v z =
      (C.readJ R b v i z,C.readΦ P R θ b v i z) := by
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  let k := fun t => chartJ C R i t z
  let φ := fun t => chartForm C θ i t z
  have hj : ∀ u, k b (k b u) = -u := fun u => (laws h hb (C.mem i z hz) u).1
  have hu : UnitDomain C R b i b z := by
    change IsUnit (factor (k b) (k b))
    rw [factor_center hj]
    exact isUnit_one
  have hs := smooth_coord C h hb i hz hb hu
  have da := (hasFDerivAt_id (𝕜 := ℝ) b).prodMk (hasFDerivAt_const z b)
  have h₀ := ((hs.differentiableAt (by simp)).hasFDerivAt.comp (f := fun t => (t,z)) b da)
  have h₁ := DFunLike.congr_fun h₀.fst.fderiv v
  have h₂ := DFunLike.congr_fun h₀.snd.fderiv v
  change fderiv ℝ (fun t => logJ (k b) (k t) (1,0)) b v =
    (parameter (coord C R θ b i) b v z).1 at h₁
  change fderiv ℝ (fun t => logForm (k b) (k t) (φ b) (φ t) (1,0)) b v =
    (parameter (coord C R θ b i) b v z).2 at h₂
  have ha : ContDiffAt ℝ ∞ (fun t => (t,axis H e z)) b :=
    contDiffAt_id.prodMk contDiffAt_const
  obtain ⟨hk,hφ⟩ := (h.smooth b hb _ _ (C.mem i z hz)).2
  have dk : ContDiffAt ℝ ∞ k b := hk.comp b ha
  have dφ : ContDiffAt ℝ ∞ φ b := hφ.comp b ha
  obtain ⟨e₁,e₂⟩ := log_derivative dk dφ hj (1,0) v
  have d₀ := (hasFDerivAt_id (𝕜 := ℝ) b).prodMk (hasFDerivAt_const (axis H e z) b)
  have h₃ : fderiv ℝ k b v = variation (R (C.idx i)) b v (axis H e z) :=
    DFunLike.congr_fun (((hk.differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun t => (t,axis H e z)) b d₀).fderiv) v
  have h₄ : fderiv ℝ φ b v = variation (θ (C.idx i)) b v (axis H e z) :=
    DFunLike.congr_fun (((hφ.differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun t => (t,axis H e z)) b d₀).fderiv) v
  apply Prod.ext
  · rw [← h₁,e₁,h₃];rfl
  · rw [← h₂,e₂,h₃,h₄]
    exact congrArg (fun a => variation (θ (C.idx i)) b v (axis H e z) (1,0) - a)
      (forced_term C hg h hb hn i hz v)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
end
