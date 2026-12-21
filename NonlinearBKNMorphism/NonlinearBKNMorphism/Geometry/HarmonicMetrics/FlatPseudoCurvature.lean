import NonlinearBKNMorphism.Geometry.HarmonicMetrics.MatrixWirtingerEquations
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.LocalSimpsonOperators
import NonlinearBKNMorphism.Geometry.HiggsBundles.PseudocurvatureCorrespondence
import Mathlib.Tactic.Module

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NzLean.Algebra.RealFormDifferentialExtension NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff

namespace ComplexFiberBundle.Geometry.HarmonicMetrics
open Siu
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "i₀" => Complex.I
local notation "h₀" => (2:ℂ)⁻¹

local instance liftHmatrixTopology : TopologicalSpace Mat :=
  (inferInstance : NormedAddCommGroup Mat).toUniformSpace.toTopologicalSpace
local instance liftHmatrixCModule : Module ℂ Mat :=
  (inferInstance : NormedSpace ℂ Mat).toModule
local instance liftHmatrixModule : Module ℝ Mat :=
  (inferInstance : NormedSpace ℝ Mat).toModule

section Test
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

private def wtOp (p : Bool) (u : E) : (E →L[ℝ] Mat) →L[ℝ] Mat :=
  let ev : E →L[ℝ] ((E →L[ℝ] Mat) →L[ℝ] Mat) := ContinuousLinearMap.apply ℝ Mat
  if p then h₀ • (ev u - i₀ • ev (i₀ • u)) else h₀ • (ev u + i₀ • ev (i₀ • u))

private theorem wtOp_apply (p : Bool) (u : E) (A : E →L[ℝ] Mat) :
    wtOp p u A = splitC p (A u) (A (i₀ • u)) := by
  cases p <;> rfl

/-- Pass a Wirtinger derivative through a faithful finite dimensional
test map. The ambient matrix derivative also proves differentiability
of the original Lie-algebra coefficient. -/
private theorem test_coeff (σ : V →L[ℂ] Mat) (hi : Function.Injective σ)
    (J : E →L[ℝ] E) (hJ : ∀ u, J u = i₀ • u)
    (B : E → E →L[ℝ] Mat) (x : E) (hB : DifferentiableAt ℝ B x)
    (p : Bool) (c : ℂ) (u : E) (q : E → V)
    (he : ∀ᶠ z in 𝓝 (0:E), σ (q z) = c • partAt J B (x+z) p u) :
    DifferentiableAt ℝ q 0 ∧ σ (q 0) = c • partAt J B x p u ∧
    ∀ v : E, σ (delta false q 0 v) = c • antiPartAt J B x p v u := by
  let R := c • wtOp (n := n) p u
  have hr (A : E →L[ℝ] Mat) : R A = c • splitC p (A u) (A (J u)) := by
    change c • wtOp p u A = _
    rw [wtOp_apply,hJ]
  have ht : HasFDerivAt (fun z => x + z) (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (𝕜:=ℝ) (0:E)).const_add x
  have hd : HasFDerivAt (fun z => σ (q z)) (R.comp (fderiv ℝ B x)) 0 := by
    have h : HasFDerivAt B (fderiv ℝ B x) (x+0) := by rw [add_zero]; exact hB.hasFDerivAt
    have hg := R.hasFDerivAt.comp 0 (h.comp 0 ht)
    apply HasFDerivAt.congr_of_eventuallyEq hg
    filter_upwards [he] with z hz
    exact hz.trans (hr (B (x+z))).symm
  have dq : DifferentiableAt ℝ q 0 := by
    obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective σ.toLinearMap
      (LinearMap.ker_eq_bot.mpr hi)
    have heq : q = L.toContinuousLinearMap ∘ (fun z => σ (q z)) := by
      funext z
      exact (DFunLike.congr_fun hL (q z)).symm
    have hl := (L.toContinuousLinearMap.restrictScalars ℝ).differentiableAt.comp 0 hd.differentiableAt
    rw [heq]
    exact hl
  refine ⟨dq,by simpa only [add_zero] using he.self_of_nhds,fun v => ?_⟩
  have hm := ((σ.restrictScalars ℝ).hasFDerivAt.comp 0 dq.hasFDerivAt).unique hd
  have hh (w : E) : σ (fderiv ℝ q 0 w) =
      c • splitC p (fderiv ℝ B x w u) (fderiv ℝ B x w (J u)) :=
    (DFunLike.congr_fun hm w).trans (hr _)
  change σ (coeff01 (fderiv ℝ q 0 v) (fderiv ℝ q 0 (i₀ • v))) = _
  rw [coeff01,map_smul,map_add,map_smul,hh,hh]
  unfold antiPartAt
  rw [hJ v]
  exact split_scale false c _ _

end Test

variable (G : ComplexManifold.{u}) [Group G.carrier]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    (K : Subgroup G.carrier) (X : Submodule ℝ G.model) [ChartedSpace X K]
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    [FiniteDimensional ℂ G.model]
    (S : ComplexManifold.{u}) [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    (a : S.model → G.carrier) (x : S.model)

local notation "Γ" => flatB G K X hsplit a x
local notation "Φ" => flatT G K X hsplit a x

omit [IsScalarTower ℝ ℂ S.model] in
/-- Vanishing for the actual local Lie-algebra valued operators, tested
through a faithful matrix differential. The matrix one-form B is the
logarithmic derivative of the reduction matrix. -/
theorem flat_pseudo_zero
    (σ : G.model →L[ℂ] Mat) (hi : Function.Injective σ)
    (hbr : ∀ u v, σ (algebraBracket (unitProduct G) u v) = σ u * σ v - σ v * σ u)
    (J : S.model →L[ℝ] S.model) (hJ : ∀ u, J u = i₀ • u)
    (B : S.model → S.model →L[ℝ] Mat) (hB : DifferentiableAt ℝ B x)
    (he : ∀ᶠ y in 𝓝 x, ∀ v, (-2:ℂ) • σ (localAlpha G K X hsplit a y v) = B y v)
    (hMC : ∀ u v, fderiv ℝ B x u v - fderiv ℝ B x v u = -br (B x u) (B x v))
    (hT : ∀ u v, T J B x u v = 0)
    (hcom : ∀ u v, br (B x u) (B x v) - br (B x (J u)) (B x (J v)) = 0 ∧
      br (B x u) (B x (J v)) + br (B x (J u)) (B x v) = 0) :
    (∀ u, DifferentiableAt ℝ (Γ u) 0) ∧ (∀ u, DifferentiableAt ℝ (Φ u) 0) ∧
    (∀ u v, principal02 S G Γ u v = 0) ∧ (∀ u v, principal11 S G Γ Φ u v = 0) ∧
    (∀ u v, algebraBracket (unitProduct G) (Φ u 0) (Φ v 0) = 0) ∧
    (∀ u v, principalValue S G Γ Φ u v = 0) := by
  have hj (v : S.model) : J (J v) = -v := by
    rw [hJ,hJ,smul_smul,Complex.I_mul_I,neg_one_smul]
  obtain ⟨h02,h11,h20⟩ := split_equations J B x hj hMC hT hcom
  have ha : ∀ᶠ z in 𝓝 (0:S.model), ∀ v,
      σ (localAlpha G K X hsplit a (x+z) v) = (-h₀) • B (x+z) v := by
    have ht : Tendsto (fun z => x+z) (𝓝 (0:S.model)) (𝓝 x) := by
      have hh : Tendsto (fun z => x + z) (𝓝 (0:S.model)) (𝓝 (x+0)) :=
        (continuous_const.add continuous_id : Continuous (fun z : S.model => x + z)).tendsto 0
      rwa [add_zero] at hh
    filter_upwards [ht.eventually he] with z hz v
    rw [← hz v,← inv_neg,inv_smul_smul₀ (by norm_num : (-2:ℂ) ≠ 0)]
  have hb (u : S.model) : ∀ᶠ z in 𝓝 (0:S.model), σ (Γ u z) =
      h₀ • partAt J B (x+z) false u := by
    filter_upwards [ha] with z hz
    rw [flatB,map_neg,coeff01,map_smul,map_add,map_smul,hz,hz]
    have h := split_scale false (-h₀) (B (x+z) u) (B (x+z) (i₀ • u))
    unfold partAt
    rw [hJ]
    exact (congrArg Neg.neg h).trans (by rw [neg_smul,neg_neg])
  have ht (u : S.model) : ∀ᶠ z in 𝓝 (0:S.model), σ (Φ u z) =
      (-h₀) • partAt J B (x+z) true u := by
    filter_upwards [ha] with z hz
    rw [flatT,coeff10,map_smul,map_sub,map_smul,hz,hz]
    unfold partAt
    rw [hJ]
    exact split_scale true (-h₀) _ _
  have hΓ (u : S.model) := test_coeff σ hi J hJ B x hB false h₀ u (Γ u) (hb u)
  have hΦ (u : S.model) := test_coeff σ hi J hJ B x hB true (-h₀) u (Φ u) (ht u)
  have q02 (u v : S.model) : principal02 S G Γ u v = 0 := by
    apply hi
    rw [principal02,map_zero,map_add,map_sub,(hΓ v).2.2,(hΓ u).2.2,hbr,
      (hΓ u).2.1,(hΓ v).2.1]
    change _ - _ + br _ _ = 0
    rw [br_csmul,br_csmul',h20,smul_zero,smul_zero,add_zero,← smul_sub,h02,smul_zero]
  have q11 (u v : S.model) : principal11 S G Γ Φ u v = 0 := by
    apply hi
    rw [principal11,map_zero,map_neg,map_add,(hΦ u).2.2,hbr,(hΓ v).2.1,(hΦ u).2.1]
    change -(_ + br _ _) = 0
    rw [br_csmul',br_csmul,← smul_add,h11,smul_zero,neg_zero]
  have q20 (u v : S.model) : algebraBracket (unitProduct G) (Φ u 0) (Φ v 0) = 0 := by
    apply hi
    rw [map_zero,hbr,(hΦ u).2.1,(hΦ v).2.1]
    change br _ _ = 0
    rw [br_csmul,br_csmul',h20,smul_zero,smul_zero]
  refine ⟨fun u => (hΓ u).1,fun u => (hΦ u).1,q02,q11,q20,fun u v => ?_⟩
  rw [principalValue,q02,q11,q11,q20,q20]
  simp

/-- Transfer to all three bidegrees of the nonlinear pair through the
actual signed infinitesimal action of Lemma 5.4. -/
theorem flat_pseudo_associated
    (Y : ComplexManifold.{u}) [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [MulAction G.carrier Y.carrier] (hG : HolomorphicProduct G) (hY : HolomorphicActionOps G Y)
    (db : ∀ u, DifferentiableAt ℝ (Γ u) 0) (dt : ∀ u, DifferentiableAt ℝ (Φ u) 0)
    (h : ∀ u v, principalValue S G Γ Φ u v = 0) (y : Y.carrier) (u v : S.model) :
    fiberValue S Y (inducedFamily S G Y y (simpsonB G K X hsplit a x))
      (inducedFamily S G Y y (simpsonT G K X hsplit a x)) u v = 0 := by
  obtain ⟨hb,ht⟩ := localSimpsonIdentification G K X hsplit a x
  rw [hb,ht,local_comparison S G Y hG hY y Γ Φ db dt u v,h,map_zero]

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
