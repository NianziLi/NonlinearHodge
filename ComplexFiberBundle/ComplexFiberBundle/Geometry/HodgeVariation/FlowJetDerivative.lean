import ComplexFiberBundle.Geometry.HodgeVariation.FlowCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.UnitSectionOrbit
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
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

    (hb : b ∈ U) {φ : ι → ℂ → Z}
    (i : ι) {z : ℂ} (hz : z ∈ (j.e i).target)


variable (hn : Normal C R θ b φ)
variable {X : fields A} {r : ℝ} {ψ : ℝ → Q → Q} {χ : ℝ → S → S}
    (hf : BundleFlow A X.val r ψ χ)

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include h hb hz hf in
theorem path_speed (u : ℂ × Z) :
    let k := fun t => pathJ C R b ψ i (t,z)
    let ξ := fun t => pathForm C θ b ψ i (t,z)
    (fderiv ℝ k 0 1 u,fderiv ℝ ξ 0 1 u) =
      orbitMap A R θ b X (C.idx i) (C.origin i z hz) u := by
  intro k ξ
  have ha : HasDerivAt (fun t : ℝ => (t,z)) (1,0) 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
  obtain ⟨hk,hξ⟩ := (path_smooth C h hb i hz hf).self_of_nhds
  have h₁ : DifferentiableAt ℝ k 0 := (hk.differentiableAt (by simp)).comp
    (f := fun t => (t,z)) 0 ha.differentiableAt
  have h₂ : DifferentiableAt ℝ ξ 0 := (hξ.differentiableAt (by simp)).comp
    (f := fun t => (t,z)) 0 ha.differentiableAt
  have hr := (h₁.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) u)).prodMk
    (h₂.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) u))
  simp only [map_zero,add_zero,deriv] at hr
  exact hr.unique (TensorJet.derivative h hb X hf (C.idx i) (C.origin i z hz) u)

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include h hb hz hf in
theorem path_log_derivative :
    let j₀ := chartJ C R i b z
    let θ₀ := chartForm C θ i b z
    let w := orbitMap A R θ b X (C.idx i) (C.origin i z hz)
    parameter (pathCoord C R θ b ψ i) 0 1 z =
      ((w (1,0)).1,(w (1,0)).2 - (2 : ℝ)⁻¹ • θ₀ (w (j₀ (1,0))).1) := by
  intro j₀ θ₀ w
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  let k := fun t => pathJ C R b ψ i (t,z)
  let ξ := fun t => pathForm C θ b ψ i (t,z)
  obtain ⟨hk,hξ⟩ := (path_smooth C h hb i hz hf).self_of_nhds
  have ha : ContDiffAt ℝ ∞ (fun t : ℝ => (t,z)) 0 := contDiffAt_id.prodMk contDiffAt_const
  have d₁ : ContDiffAt ℝ ∞ k 0 := hk.comp (f := fun t => (t,z)) 0 ha
  have d₂ : ContDiffAt ℝ ∞ ξ 0 := hξ.comp (f := fun t => (t,z)) 0 ha
  obtain ⟨hk₀,hξ₀⟩ := path_initial (R := R) (θ := θ) (b := b) C i hz hf
  change k 0 = j₀ at hk₀
  change ξ 0 = θ₀ at hξ₀
  have hj : ∀ u, k 0 (k 0 u) = -u := by
    rw [hk₀]
    exact fun u => (laws h hb (C.mem i z hz) u).1
  have hd := (path_coord_smooth C h hb i hz hf).self_of_nhds.differentiableAt (by simp)
  have da := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const z 0)
  have d := hd.hasFDerivAt.comp (f := fun t => (t,z)) 0 da
  have h₁ := DFunLike.congr_fun d.fst.fderiv 1
  have h₂ := DFunLike.congr_fun d.snd.fderiv 1
  change fderiv ℝ (fun t => logJ (k 0) (k t) (1,0)) 0 1 =
    (parameter (pathCoord C R θ b ψ i) 0 1 z).1 at h₁
  change fderiv ℝ (fun t => logForm (k 0) (k t) (ξ 0) (ξ t) (1,0)) 0 1 =
    (parameter (pathCoord C R θ b ψ i) 0 1 z).2 at h₂
  obtain ⟨e₁,e₂⟩ := log_derivative d₁ d₂ hj (1,0) 1
  have he (u) : (fderiv ℝ k 0 1 u,fderiv ℝ ξ 0 1 u) = w u :=
    path_speed C h hb i hz hf u
  apply Prod.ext
  · rw [← h₁,e₁]
    exact congrArg Prod.fst (he (1,0))
  · rw [← h₂,e₂,hk₀,hξ₀,← he,← he]

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include hn hz in
theorem path_defect_derivative [T2Space Q] [CompactSpace S] (v : Base m)
    (hf : BundleFlow A (orbitField K b v) r ψ χ) :
    parameter (pathCoord C R θ b ψ i) 0 1 z =
      readValue C φ (orbitMap A R θ b ⟨orbitField K b v,induced h hb v⟩) i z := by
  let X : fields A := ⟨orbitField K b v,induced h hb v⟩
  have hw := path_log_derivative C h hb i hz (X := X) hf
  dsimp only [X] at hw
  rw [hw,read_defect C h hb i hz hn,defect_eq h hb]
  let k := chartJ C R i b z
  let ξ := chartForm C θ i b z
  let a : ℂ × Z := (1,0)
  let d := fun w => variation (R (C.idx i)) b w (axis H e z)
  let f := fun w => variation (θ (C.idx i)) b w (axis H e z)
  have he : k (d v a) = Complex.I • d v a := hn.complex i z hz _
  have ht (y) : ξ (k y) = Complex.I • ξ y := (laws h hb (C.mem _ _ hz) y).2
  have hc (w) : (2 : ℝ)⁻¹ • ξ (d w (k a)) = correction C φ R b w i z :=
    forced_term C h hb i hz hn w
  apply Prod.ext
  · change k (d v a) - d (Complex.I • v) a = _
    rw [he]
    rfl
  · change Complex.I • f v a - f (Complex.I • v) a -
        (2 : ℝ)⁻¹ • ξ (k (d v (k a)) - d (Complex.I • v) (k a)) =
      Complex.I • (f v a - correction C φ R b v i z) -
        (f (Complex.I • v) a - correction C φ R b (Complex.I • v) i z)
    rw [map_sub,ht,smul_sub,smul_comm ((2 : ℝ)⁻¹) Complex.I,hc,hc,smul_sub]
    abel

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
end
