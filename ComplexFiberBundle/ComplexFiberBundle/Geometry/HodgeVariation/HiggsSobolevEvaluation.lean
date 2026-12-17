import ComplexFiberBundle.Geometry.HodgeVariation.SquareSobolevEvaluation
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsSmoothSolutions


noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
namespace ComplexFiberBundle.Geometry.HodgeVariation.SobolevPoint
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

open LieAlgebra
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open Complex

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {Y : Type*} [TopologicalSpace Y] {C : GroupFrame G L n} {P : Principal C j Y}


/-- The square with centre x and side r in chart coordinates. -/
def squareMap (x : ℂ) (r : ℝ) (p : Plane) : ℂ :=
  x + (r : ℂ) * (((p.1 - 1/2:ℝ):ℂ) + ((p.2 - 1/2:ℝ):ℂ)*I)

lemma square_contDiff (x : ℂ) (r : ℝ) : ContDiff ℝ 2 (squareMap x r) := by
  have h1 : ContDiff ℝ 2 (fun p : Plane => ((p.1 - 1/2:ℝ):ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)
  have h2 : ContDiff ℝ 2 (fun p : Plane => ((p.2 - 1/2:ℝ):ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_snd.sub contDiff_const)
  exact contDiff_const.add (contDiff_const.mul (h1.add (h2.mul contDiff_const)))

lemma map_inside (x : ℂ) (r : ℝ) (hr : 0 < r) (p : Plane) (hp : p ∈ box) :
    squareMap x r p ∈ closedBall x r := by
  rw [mem_closedBall,dist_eq_norm,squareMap,add_sub_cancel_left,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hr.le]
  have h₁ : |p.1-1/2| ≤ 1/2 := abs_le.mpr
    ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩
  have h₂ : |p.2-1/2| ≤ 1/2 := abs_le.mpr
    ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  refine mul_le_of_le_one_right hr.le ((norm_add_le _ _).trans ?_)
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  linarith

lemma covers_ball (x : ℂ) (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : z ∈ ball x (r/2)) :
    ∃ p : box, squareMap x r p = z := by
  rw [mem_ball,dist_eq_norm] at hz
  have h (v : ℝ) (hv : |v| ≤ ‖z-x‖) : v/r + 1/2 ∈ seg := by
    have hv' := abs_lt.mp (hv.trans_lt hz)
    have h₁ : -(1/2:ℝ) < v/r := (lt_div_iff₀ hr).mpr (by linarith)
    have h₂ : v/r < 1/2 := (div_lt_iff₀ hr).mpr (by linarith)
    exact ⟨by linarith,by linarith⟩
  refine ⟨⟨((z-x).re/r+1/2,(z-x).im/r+1/2),
    h _ (abs_re_le_norm _),h _ (abs_im_le_norm _)⟩,?_⟩
  apply Complex.ext <;> simp [squareMap] <;> field_simp <;> ring

abbrev localSpace (n : ℕ) := PiLp 2 (fun _ : Fin n => ↥W22)

def evaluate (n : ℕ) (p : box) : localSpace n →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi (fun k => (eval p).comp (PiLp.proj 2 (fun _ : Fin n => ↥W22) k))

lemma evaluate_norm (n : ℕ) (p : box) : ‖evaluate n p‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  exact ((eval p).le_opNorm (v k)).trans
    (mul_le_mul (eval_norm p) (PiLp.norm_apply_le v k) (norm_nonneg _) (by norm_num))

def chartComponent (P : Principal C j Y) (i : ι) (x : ℂ) (r : ℝ) (hr : 0 < r)
    (hD : closedBall x r ⊆ (j.e i).target) (k : Fin n) :
    smoothPairs P →ₗ[ℂ] coefficients where
  toFun v := ⟨fun p => C.B.equivFun (v.val.2 i (squareMap x r p)) k,by
    intro p hp
    let ℓ := (LinearMap.proj k : (Fin n → ℂ) →ₗ[ℂ] ℂ).comp C.B.equivFun.toLinearMap
    have hc := v.property.2.2.1 i _ (hD (map_inside x r hr p hp)) ℓ
    exact (hc.of_le (show (2:ℕ∞ω) ≤ ∞ from by simp)).comp p (square_contDiff x r).contDiffAt⟩
  map_add' v w := by
    apply Subtype.ext
    funext p
    change C.B.equivFun (v.val.2 i (squareMap x r p) + w.val.2 i (squareMap x r p)) k = _
    rw [map_add]
    rfl
  map_smul' c v := by
    apply Subtype.ext
    funext p
    change C.B.equivFun (c • v.val.2 i (squareMap x r p)) k = _
    rw [map_smul]
    rfl

def chartJet (P : Principal C j Y) (i : ι) (x : ℂ) (r : ℝ) (hr : 0 < r)
    (hD : closedBall x r ⊆ (j.e i).target) : smoothPairs P →ₗ[ℂ] localSpace n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ↥W22)).symm.toLinearMap.comp
    (LinearMap.pi fun k => smoothJet.comp (chartComponent P i x r hr hD k))

theorem evaluate_chartJet (P : Principal C j Y) (i : ι) (x : ℂ) (r : ℝ) (hr : 0 < r)
    (hD : closedBall x r ⊆ (j.e i).target) (p : box) (v : smoothPairs P) :
    evaluate n p (chartJet P i x r hr hD v) =
      C.B.equivFun (v.val.2 i (squareMap x r p)) := by
  funext k
  exact representative_smooth (chartComponent P i x r hr hD k v) p

/-- The same bounded point functional applies to the quadratic solution
locus and to its linear kernel, with no differentiable family assumed. -/
theorem fixed_curve_evaluation (H : FixedPair P) (i : ι) (x : ℂ) (r : ℝ) (hr : 0 < r)
    (hD : closedBall x r ⊆ (j.e i).target) :
    ∀ z ∈ ball x (r/2), ∃ ev : localSpace n →L[ℂ] (Fin n → ℂ),
      ‖ev‖ ≤ 2 ∧
      (∀ v : smoothPairs P, ev (chartJet P i x r hr hD v) = C.B.equivFun (v.val.2 i z)) ∧
      (∀ S : CurveSolution P,
        C.B.equivFun (H.phi i z) + ev (chartJet P i x r hr hD (increment H S)) =
          C.B.equivFun (S.phi i z)) ∧
      ∀ v : (linearPart H).ker, ev (chartJet P i x r hr hD v.val) =
        C.B.equivFun ((kernelEquiv H v).val.2 i z) := by
  intro z hz
  obtain ⟨p,rfl⟩ := covers_ball x r hr z hz
  refine ⟨evaluate n p,evaluate_norm n p,evaluate_chartJet P i x r hr hD p,?_,?_⟩
  · intro S
    rw [evaluate_chartJet,← map_add]
    exact congrArg C.B.equivFun (coefficient_increment H S i _)
  · intro v
    exact evaluate_chartJet P i x r hr hD p v.val

end ComplexFiberBundle.Geometry.HodgeVariation.SobolevPoint
end
