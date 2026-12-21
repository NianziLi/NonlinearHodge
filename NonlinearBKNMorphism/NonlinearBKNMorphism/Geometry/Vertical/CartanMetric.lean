import NonlinearBKNMorphism.Geometry.Vertical.RealChange

/-!
# A horizontal metric equation without holomorphic horizontal lifts

Cartan's identity controls the full real vertical derivative. Averaging
the identity on (a,b) and (Ia,Ib) selects precisely the complex-linear
part of that derivative, which occurs in the vertical connection.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vertical.Native

open Filter Complex
open scoped ContDiff Topology

universe u
set_option maxHeartbeats 700000
variable {B W : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
  {F : B × W → W} {x : B × W} {v : B}
  {α : B × W → W →ₗ[ℝ] W →ₗ[ℝ] ℝ}

theorem averaged_metric
    (hi : ∀ᶠ y in 𝓝 x, ∀ a b, α y (I • a) (I • b) = α y a b)
    (hd : ∀ a b, fderiv ℝ (fun y => α y a b) x (v,F x) =
      α x (-(fderiv ℝ F x (0,a))) b + α x a (-(fderiv ℝ F x (0,b)))) (a b : W) :
    fderiv ℝ (fun y => α y a b) x (v,F x) =
      α x (-verticalPrime F x a) b + α x a (-verticalPrime F x b) := by
  have he : (fun y => α y (I • a) (I • b)) =ᶠ[𝓝 x] fun y => α y a b :=
    hi.mono fun _ h => h a b
  have h := hd (I • a) (I • b)
  have hj (c d : W) : α x c (I • d) = -α x (I • c) d := by
    rw [← hi.self_of_nhds c (I • d),smul_smul,I_mul_I,neg_one_smul,map_neg]
  have hk (c d : W) : α x (I • c) d = -α x c (I • d) := by rw [hj c d,neg_neg]
  rw [he.fderiv_eq,hj,hk a] at h
  have e (c : W) : -verticalPrime F x c = (2 : ℝ)⁻¹ •
      (-(fderiv ℝ F x (0,c)) - I • (-(fderiv ℝ F x (0,I • c)))) := by
    change -((2 : ℂ)⁻¹ • (fderiv ℝ F x (0,c) - I • fderiv ℝ F x (0,I • c))) = _
    have hv (w : W) : (2 : ℂ)⁻¹ • w = (2 : ℝ)⁻¹ • w := by
      simpa using IsScalarTower.algebraMap_smul ℂ ((2 : ℝ)⁻¹) w
    rw [hv,← smul_neg,neg_sub,smul_neg I,sub_neg_eq_add,add_comm,← sub_eq_add_neg]
  rw [e,e,map_smul,map_smul,map_sub,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,
    smul_eq_mul,smul_eq_mul]
  linarith [hd a b]

omit [IsScalarTower ℝ ℂ W] in
theorem verticalPrime_I (F : B × W → W) (x : B × W) (a : W) :
    verticalPrime F x (I • a) = I • verticalPrime F x a := by
  change (2 : ℂ)⁻¹ • (fderiv ℝ F x (0,I • a) - I • fderiv ℝ F x (0,I • I • a)) =
    I • ((2 : ℂ)⁻¹ • (fderiv ℝ F x (0,a) - I • fderiv ℝ F x (0,I • a)))
  rw [smul_smul,I_mul_I,neg_one_smul,show ((0:B),-a) = -((0:B),a) by simp,
    map_neg,smul_neg,sub_neg_eq_add,smul_comm I,smul_sub,smul_smul,I_mul_I,
    neg_one_smul,sub_neg_eq_add,add_comm]

end NonlinearBKNMorphism.Vertical.Native
