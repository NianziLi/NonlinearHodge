import NonlinearBKNMorphism.Analysis.HarmonicMaps.CartanIntegration
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CartanHorizontalCurvature
import NonlinearBKNMorphism.Algebra.LieTheory.SmoothCartanCosetInjection

/-!
The real Lie algebra involution of a compact real form integrates to
a global real smooth involution whenever the group retracts onto that
form. Its derivative reverses the imaginary summand.
-/
noncomputable section
open Filter Set Topology ChartedSpace IsManifold
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.Algebra.LocalHolomorphicIntegration
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieGroups.CentralExtension

namespace ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry
set_option maxHeartbeats 2700000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

variable {E X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem bracket_pair (b : E →L[ℂ] (E →L[ℂ] E)) (x y s t : E) :
    b (x + Complex.I • y) (s + Complex.I • t) =
      (b x s - b y t) + Complex.I • (b x t + b y s) := by
  simp only [map_add,map_smul,add_apply,smul_apply,smul_add]
  rw [← mul_smul,Complex.I_mul_I,neg_one_smul]
  abel

private theorem reflection [FiniteDimensional ℝ E] (j : X →L[ℝ] E)
    (hs : Function.Bijective (fun z : X × X => j z.1 + Complex.I • j z.2))
    (b : E →L[ℂ] (E →L[ℂ] E)) (d : X →L[ℝ] (X →L[ℝ] X))
    (hb : ∀ x y, j (d x y) = b (j x) (j y)) :
    ∃ a : E →L[ℝ] E, (∀ x, a (j x) = j x) ∧
      (∀ x, a (Complex.I • j x) = -(Complex.I • j x)) ∧
      (∀ x, a (a x) = x) ∧ (∀ x y, a (b x y) = b (a x) (a y)) := by
  let e : X × X →ₗ[ℝ] E := {
    toFun z := j z.1 + Complex.I • j z.2
    map_add' := by
      intro x y
      simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add]
      abel
    map_smul' := by
      intro r x
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_add,RingHom.id_apply]
      rw [smul_comm Complex.I r] }
  let L : (X × X) ≃ₗ[ℝ] E := LinearEquiv.ofBijective e hs
  let p : (X × X) →ₗ[ℝ] (X × X) :=
    (LinearMap.fst ℝ X X).prod (-(LinearMap.snd ℝ X X))
  let σ := L.toLinearMap.comp (p.comp L.symm.toLinearMap)
  let a : E →L[ℝ] E := ⟨σ,σ.continuous_of_finiteDimensional⟩
  have ha (x y : X) : a (j x + Complex.I • j y) = j x + Complex.I • j (-y) := by
    change L (p (L.symm (L (x,y)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨a,?_,?_,?_,?_⟩
  · intro x
    simpa using ha x 0
  · intro y
    simpa using ha 0 y
  · intro u
    obtain ⟨⟨x,y⟩,rfl⟩ := hs.surjective u
    dsimp only
    rw [ha,ha,neg_neg]
  · intro u v
    obtain ⟨⟨x,y⟩,rfl⟩ := hs.surjective u
    obtain ⟨⟨w,z⟩,rfl⟩ := hs.surjective v
    dsimp only
    rw [ha,ha,bracket_pair,bracket_pair,← hb,← hb,← hb,← hb,← map_sub,← map_add,ha]
    simp only [map_neg,neg_apply,neg_neg,smul_neg]
    simp only [hb,map_sub,map_add]
    rw [← neg_add,smul_neg]

private theorem compare_bracket
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℂ,E) ∞ G] [LieGroup 𝓘(ℝ,E) ∞ G]
    (x y : E) :
    tangentBracket ℝ E G x y = tangentBracket ℂ E G x y := by
  let b := unitCoord E G
  have h₁ : ContMDiff ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) ∞
      (fun p : G × G => p.1) := contMDiff_fst
  have h₂ : ContMDiff ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) ∞
      (fun p : G × G => p.2) := contMDiff_snd
  have hc : ContDiffAt ℂ ∞ (Function.uncurry (conjugationCoord E G)) (b,b) :=
    pairCoordinates ℂ E (fun p : G × G => p.1 * p.2 * p.1⁻¹)
      ((h₁.mul h₂).mul h₁.inv) 1 1 1 (by simp)
  have hd : HasFDerivAt (adjointCoord ℂ E G) (tangentBracket ℂ E G) b := by
    have h : ContDiffAt ℂ 1 (adjointCoord ℂ E G) b := by
      unfold adjointCoord
      exact ContDiffAt.fderiv (f := conjugationCoord E G)
        (g := fun _ : E => b) hc contDiffAt_const (by decide)
    exact (h.differentiableAt (by decide)).hasFDerivAt
  have eq : (fun z => adjointCoord ℝ E G z y) =ᶠ[𝓝 b] (fun z => adjointCoord ℂ E G z y) := by
    have hnear : ∀ᶠ p in 𝓝 (b,b), ContDiffAt ℂ 1
        (Function.uncurry (conjugationCoord E G)) p :=
      (hc.of_le (by simp)).eventually (by simp)
    have t : ContinuousAt (fun z : E => (z,b)) b := continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [t.eventually hnear] with z hz
    have dg : DifferentiableAt ℂ (conjugationCoord E G z) b :=
      (hz.differentiableAt (by simp)).comp b
        ((differentiableAt_const z).prodMk differentiableAt_id)
    exact DFunLike.congr_fun (dg.hasFDerivAt.restrictScalars ℝ).fderiv y
  have a := evaluationDerivative (chartAdjointDerivative E G) y
  have d := ((ContinuousLinearMap.apply ℂ E y).hasFDerivAt.comp b hd).restrictScalars ℝ
  exact DFunLike.congr_fun (a.unique (d.congr_of_eventuallyEq eq)) x

theorem compactRealFormInvolution
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G]
    (hG : IsComplexReductive E G) (K : Subgroup G) [ChartedSpace X K]
    [LieGroup 𝓘(ℝ,X) ∞ K] [CompactSpace K]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ K.subtype)
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X E K.subtype z.1 + Complex.I • differential X E K.subtype z.2))
    (H : G × unitInterval → G) (hH : Continuous H)
    (h0 : ∀ g, H (g,0) = g) (hEnd : ∀ g, H (g,1) ∈ K)
    (hK : ∀ g ∈ K, ∀ t, H (g,t) = g) :
    ∃ σ : G →* G, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ σ ∧ Function.Involutive σ ∧
      (∀ k ∈ K, σ k = k) ∧ ∀ x : X,
        differential E E σ (Complex.I • differential X E K.subtype x) =
          -(Complex.I • differential X E K.subtype x) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : LieGroup 𝓘(ℝ,E) ∞ G := cartanRealLieGroup hG
  obtain ⟨a,ha,hm,hs,hb⟩ := reflection (differential X E K.subtype) hsplit
    (tangentBracket ℂ E G) (tangentBracket ℝ X K)
    (CartanHorizontalCurvature.inclusion_bracket X E K hi)
  have hj : ∀ x y, a (tangentBracket ℝ E G x y) = tangentBracket ℝ E G (a x) (a y) := by
    intro x y
    rw [compare_bracket,compare_bracket,hb]
  obtain ⟨σ,hσ,hf,hk,dσ⟩ :=
    CartanContinuation.integrateReflection K hi ha hs hj H hH h0 hEnd hK
  exact ⟨σ,hσ,hf,hk,by rw [dσ];exact hm⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry
end