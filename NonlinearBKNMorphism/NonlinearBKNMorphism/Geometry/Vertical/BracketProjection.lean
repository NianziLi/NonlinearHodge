import NonlinearBKNMorphism.Geometry.Vertical.AntiMatrix

/-!
# The mixed Lie bracket on a product chart

The real and imaginary fields below represent a complex tangent field
with the factor 1/2 used by tangentAction. The antiholomorphic field
can have a varying base component. Its derivative cancels when the
bracket is projected along the antiholomorphic distribution.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vertical.Native

open Filter Complex VectorField Linearization Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open scoped Topology ContDiff

universe u
set_option maxHeartbeats 600000
variable {B W : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]

local notation "U" => B × W

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bracketRe (X Y Z Q : E → E) (p : E) : E :=
  (2:ℝ)⁻¹ • (lieBracket ℝ X Z p - lieBracket ℝ Y Q p)

def bracketIm (X Y Z Q : E → E) (p : E) : E :=
  (2:ℝ)⁻¹ • (lieBracket ℝ X Q p + lieBracket ℝ Y Z p)
end

private theorem bracket_split (u v a b c d : W) :
    splitC false ((2:ℝ)⁻¹ • (u-a-(-(I • v)+d))) ((2:ℝ)⁻¹ • (-(I • u)+b+(v-c))) =
      splitC false u v - splitC true (splitC false a c) (splitC false b d) := by
  have cv (w : W) : (2:ℂ)⁻¹ • w = (2:ℝ)⁻¹ • w := by
    have h : (((2:ℝ)⁻¹ : ℝ) : ℂ) • w = (2:ℝ)⁻¹ • w := IsScalarTower.algebraMap_smul ℂ ((2:ℝ)⁻¹) w
    simpa only [Complex.ofReal_inv,Complex.ofReal_ofNat] using h
  have h : splitC false (a+d) (c-b) = splitC false a c - I • splitC false b d := by
    change (2:ℂ)⁻¹ • (a+d+I • (c-b)) =
      (2:ℂ)⁻¹ • (a+I • c) - I • (2:ℂ)⁻¹ • (b+I • d)
    rw [smul_comm I ((2:ℂ)⁻¹),← smul_sub,smul_add I,smul_smul,I_mul_I,neg_one_smul,
      smul_sub I]
    congr 1
    abel
  have hh (w : W) : splitC false w (-(I • w)) = w := by
    simpa using anti_project (0:W) w
  have sc (u v : W) : splitC false ((2:ℂ)⁻¹ • u) ((2:ℂ)⁻¹ • v) =
      (2:ℂ)⁻¹ • splitC false u v := by
    change (2:ℂ)⁻¹ • ((2:ℂ)⁻¹ • u + I • (2:ℂ)⁻¹ • v) =
      (2:ℂ)⁻¹ • (2:ℂ)⁻¹ • (u + I • v)
    rw [smul_comm I ((2:ℂ)⁻¹),← smul_add]
  have er : u-a-(-(I • v)+d) = u+I • v-(a+d) := by abel
  have ei : -(I • u)+b+(v-c) = -(I • (u+I • v))-(c-b) := by
    rw [smul_add,smul_smul,I_mul_I,neg_one_smul]
    abel
  rw [← cv,← cv,sc,er,ei,anti_sub,hh,h,smul_sub]
  rfl

variable {X Y Z Q : B × W → B × W} {F : B × W → W} {x : B × W} {G : B × W → B →L[ℝ] W}

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
private theorem split_deriv (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hG : DifferentiableAt ℝ G x)
    (he : ∀ᶠ y in 𝓝 x, splitC false (X y).2 (Y y).2 = G y (X y).1) (t : U) :
    splitC false (fderiv ℝ X x t).2 (fderiv ℝ Y x t).2 =
      fderiv ℝ (fun y => G y (X x).1) x t + G x (fderiv ℝ X x t).1 := by
  let L := ((2 : ℂ)⁻¹ •
    (ContinuousLinearMap.fst ℂ W W + I • ContinuousLinearMap.snd ℂ W W)).restrictScalars ℝ
  have h : L ∘ (fun y => ((X y).2,(Y y).2)) =ᶠ[𝓝 x] (fun y => G y (X y).1) := he
  have hl := L.hasFDerivAt.comp x ((hasFDerivAt_snd.comp x hX.hasFDerivAt).prodMk
    (hasFDerivAt_snd.comp x hY.hasFDerivAt))
  have hr := hG.hasFDerivAt.clm_apply (hasFDerivAt_fst.comp x hX.hasFDerivAt)
  have h₀ := hG.hasFDerivAt.clm_apply (hasFDerivAt_const (X x).1 x)
  have e := DFunLike.congr_fun ((hl.fderiv.symm.trans h.fderiv_eq).trans hr.fderiv) t
  have eq : fderiv ℝ (fun y => G y (X x).1) x t = fderiv ℝ G x t (X x).1 := by
    rw [h₀.fderiv]
    simp
  rw [eq,add_comm]
  exact e


/-- The base component of the mixed bracket has type (0,1). The
projection to the vertical (1,0) direction is the component derivative
corrected by the holomorphic vertical derivative of the given lift. -/
theorem model_bracket (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hG : DifferentiableAt ℝ G x) (hF : DifferentiableAt ℝ F x)
    (hI : ∀ b, G x (I • b) = -(I • G x b))
    (hb : ∀ᶠ y in 𝓝 x, (Y y).1 = I • (X y).1)
    (he : ∀ᶠ y in 𝓝 x, splitC false (X y).2 (Y y).2 = G y (X y).1)
    (hZ : ∀ᶠ y in 𝓝 x, Z y = (0,F y)) (hQ : ∀ᶠ y in 𝓝 x, Q y = (0,-(I • F y))) :
    (bracketIm X Y Z Q x).1 = I • (bracketRe X Y Z Q x).1 ∧
    splitC false (bracketRe X Y Z Q x).2 (bracketIm X Y Z Q x).2 -
        G x (bracketRe X Y Z Q x).1 =
      splitC false (fderiv ℝ F x (X x)) (fderiv ℝ F x (Y x)) -
        verticalPrime (fun y => G y (X x).1) x (F x) := by
  let J := ContinuousLinearMap.lsmul ℝ ℂ (E := B) I
  let K := ContinuousLinearMap.lsmul ℝ ℂ (E := W) I
  have ey (t : U) : (fderiv ℝ Y x t).1 = I • (fderiv ℝ X x t).1 := by
    have e : Prod.fst ∘ Y =ᶠ[𝓝 x] J ∘ (Prod.fst ∘ X) := hb
    exact DFunLike.congr_fun (((hasFDerivAt_fst.comp x hY.hasFDerivAt).fderiv.symm.trans
      e.fderiv_eq).trans (J.hasFDerivAt.comp x (hasFDerivAt_fst.comp x hX.hasFDerivAt)).fderiv) t
  have dz (t : U) : fderiv ℝ Z x t = (0, fderiv ℝ F x t) := by
    have e : Z =ᶠ[𝓝 x] fun y => (0,F y) := hZ
    rw [e.fderiv_eq, ((hasFDerivAt_const (0:B) x).prodMk hF.hasFDerivAt).fderiv]
    rfl
  have dq (t : U) : fderiv ℝ Q x t = (0, -(I • fderiv ℝ F x t)) := by
    have e : Q =ᶠ[𝓝 x] fun y => (0,-((K ∘ F) y)) := hQ
    exact DFunLike.congr_fun (e.fderiv_eq.trans ((hasFDerivAt_const (0:B) x).prodMk
      (K.hasFDerivAt.comp x hF.hasFDerivAt).neg).fderiv) t
  have eq : Q x = -((0:B),I • F x) := by simp [hQ.self_of_nhds]
  let a := (fderiv ℝ X x (0,F x)).1
  let b := (fderiv ℝ X x (0,I • F x)).1
  have hr : (bracketRe X Y Z Q x).1 = (2:ℝ)⁻¹ • (-a - I • b) := by
    simp only [bracketRe,lieBracket,dz,dq,eq,hZ.self_of_nhds,map_neg,Prod.smul_fst,
      Prod.fst_sub,Prod.fst_neg,ey,zero_sub,neg_neg,a,b]
  refine ⟨?_,?_⟩
  · rw [hr,smul_comm I ((2:ℝ)⁻¹), smul_sub,smul_neg,smul_smul,I_mul_I,neg_one_smul]
    simp only [bracketIm,lieBracket,dz,dq,eq,hZ.self_of_nhds,map_neg,Prod.smul_fst,
      Prod.fst_add,Prod.fst_sub,Prod.fst_neg,ey,zero_sub,neg_neg,a,b]
    abel_nf
  · rw [hr,map_smul,map_sub,map_neg,hI]
    have c (w : W) : (2:ℝ)⁻¹ • w = (2:ℂ)⁻¹ • w := by
      have h : (((2:ℝ)⁻¹ : ℝ) : ℂ) • w = (2:ℝ)⁻¹ • w := IsScalarTower.algebraMap_smul ℂ ((2:ℝ)⁻¹) w
      simpa only [Complex.ofReal_inv,Complex.ofReal_ofNat] using h.symm
    have hh : (2:ℝ)⁻¹ • (-G x a - -(I • G x b)) = -splitC true (G x a) (G x b) := by
      have q : -G x a - -(I • G x b) = -(G x a - I • G x b) := by abel
      rw [q,c,smul_neg]
      rfl
    rw [hh]
    simp only [bracketIm,bracketRe,lieBracket,dz,dq,eq,hZ.self_of_nhds,map_neg,Prod.smul_snd,
      Prod.snd_add,Prod.snd_sub,sub_neg_eq_add]
    rw [bracket_split,split_deriv hX hY hG he,split_deriv hX hY hG he,splitC_add]
    unfold verticalPrime
    change _ - (_ + splitC true (G x a) (G x b)) + _ = _
    abel

end NonlinearBKNMorphism.Vertical.Native
