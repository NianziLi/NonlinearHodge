import NonlinearBKNMorphism.Geometry.Subfibrations.PushedBracket

/-! Brackets of fields with coefficients in a smooth family. The families may
vary with an auxiliary parameter, while the coefficient at the center gives
a field on the target. -/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Filter VectorField Bundle NonlinearBKNMorphism.Coupling.Associated
open scoped Manifold Topology ContDiff

variable {E F B X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]

local notation "IX" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,F)
local notation "L" => 𝓘(ℝ,B)
local notation "IR" => 𝓘(ℝ,ℝ)

set_option maxHeartbeats 1600000

variable {x : X} {u v : X → B} {f : X → Y}

local notation "TY" => TangentBundle IY Y
local notation "TX" => TangentBundle IX X

private theorem moving_derivative (A : (t : X) → B →ₗ[ℝ] TangentSpace IY (f t))
    (Z : (t : Y) → TangentSpace IY t) (V : (t : X) → TangentSpace IX t)
    (hf : ContMDiff IX IY ∞ f)
    (hA : ∀ b, ContMDiffAt IX (ModelWithCorners.tangent IY) ∞
      (fun z => (⟨f z,A z b⟩ : TY)) x)
    (hZ : ContMDiffAt IY (ModelWithCorners.tangent IY) ∞ (fun z => (⟨z,Z z⟩ : TY)) (f x))
    (hu : ContMDiffAt IX L ∞ u x)
    (h : ∀ᶠ y in 𝓝 x, D E F f y (V y) = A y (u y))
    (hz : ∀ᶠ y in 𝓝 x, A y (u x) = Z (f y))
    {φ : Y → ℝ} (hφ : ∀ᶠ z in 𝓝 (f x), ContMDiffAt IY IR ∞ φ z) (a : E) :
    D E ℝ (fun z => D E ℝ (φ ∘ f) z (V z)) x a =
      D F ℝ φ (f x) (A x (D E B u x a)) +
      D F ℝ (fun z => D F ℝ φ z (Z z)) (f x) (D E F f x a) := by
  let K : X → B →L[ℝ] ℝ := fun y =>
    (D F ℝ φ (f y)).comp ((show B →ₗ[ℝ] F from A y).toContinuousLinearMap)
  have hk (b : B) : ContMDiffAt IX IR ∞ (fun z => K z b) x := by
    have ht := hφ.self_of_nhds.contMDiffAt_tangentMap (X := ⟨f x,A x b⟩) (m := ∞) (by simp)
    have h₀ := ht.comp (f := fun y => (⟨f y,A y b⟩ : TY)) x (hA b)
    simpa only [trivializationAt_model_space_apply] using!
      (contMDiffAt_totalSpace_iff.mp h₀).2
  have e : (fun z => D E ℝ (φ ∘ f) z (V z)) =ᶠ[𝓝 x] fun z => K z (u z) := by
    filter_upwards [h,(hf x).continuousAt.eventually hφ] with z hz hφ'
    have d := mfderiv_comp z (hφ'.mdifferentiableAt (by simp))
      ((hf z).mdifferentiableAt (by simp))
    exact (DFunLike.congr_fun d (V z)).trans (congrArg (D F ℝ φ (f z)) hz)
  have e₀ : (fun z => K z (u x)) =ᶠ[𝓝 x] (fun z => D F ℝ φ z (Z z)) ∘ f := by
    filter_upwards [hz] with z ht
    exact congrArg (D F ℝ φ (f z)) ht
  have d := mfderiv_comp x ((smooth_action_at (T := Z) hφ.self_of_nhds hZ).mdifferentiableAt
    (by simp)) ((hf x).mdifferentiableAt (by simp))
  exact (DFunLike.congr_fun (e.mfderiv_eq (I := IX) (I' := IR)) a).trans
    ((varying_pair hk hu a).trans (congrArg (fun t : ℝ => K x (D E B u x a) + t)
      ((DFunLike.congr_fun (e₀.mfderiv_eq (I := IX) (I' := IR)) a).trans
        (DFunLike.congr_fun d a))))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem moving_bracket (A : (t : X) → B →ₗ[ℝ] TangentSpace IY (f t))
    (C : (t : X) → W →ₗ[ℝ] TangentSpace IY (f t))
    (Z T : (t : Y) → TangentSpace IY t)
    {v : X → W} {U V : (t : X) → TangentSpace IX t}
    (hf : ContMDiff IX IY ∞ f)
    (hU : ContMDiffAt IX (ModelWithCorners.tangent IX) ∞
      (fun z => (⟨z,U z⟩ : TX)) x)
    (hV : ContMDiffAt IX (ModelWithCorners.tangent IX) ∞
      (fun z => (⟨z,V z⟩ : TX)) x)
    (hA : ∀ b, ContMDiffAt IX (ModelWithCorners.tangent IY) ∞
      (fun z => (⟨f z,A z b⟩ : TY)) x)
    (hC : ∀ b, ContMDiffAt IX (ModelWithCorners.tangent IY) ∞
      (fun z => (⟨f z,C z b⟩ : TY)) x)
    (hZ : ContMDiffAt IY (ModelWithCorners.tangent IY) ∞ (fun z => (⟨z,Z z⟩ : TY)) (f x))
    (hT : ContMDiffAt IY (ModelWithCorners.tangent IY) ∞ (fun z => (⟨z,T z⟩ : TY)) (f x))
    (hu : ContMDiffAt IX L ∞ u x) (hv : ContMDiffAt IX 𝓘(ℝ,W) ∞ v x)
    (h : ∀ᶠ y in 𝓝 x, D E F f y (U y) = A y (u y))
    (k : ∀ᶠ y in 𝓝 x, D E F f y (V y) = C y (v y))
    (hz : ∀ᶠ y in 𝓝 x, A y (u x) = Z (f y))
    (ht : ∀ᶠ y in 𝓝 x, C y (v x) = T (f y)) :
    D E F f x (mlieBracket IX U V x) =
      C x (D E W v x (U x)) - A x (D E B u x (V x)) +
        mlieBracket IY Z T (f x) := by
  apply sub_eq_zero.mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro ℓ
  erw [map_sub,sub_eq_zero]
  let c := chartAt F (f x)
  let φ := ℓ ∘ c
  have hc : ∀ᶠ z in 𝓝 (f x), ContMDiffAt IY IR ∞ φ z := by
    filter_upwards [c.open_source.eventually_mem (mem_chart_source F (f x))] with z hz
    exact (ℓ.contDiff.contMDiff _).comp z
      (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hz))
  have d : D F ℝ φ (f x) = ℓ := by
    have H := mfderiv_comp (f x) (ℓ.differentiableAt (x := c (f x))).mdifferentiableAt
      ((mdifferentiable_chart (I := IY) (f x)).mdifferentiableAt (mem_chart_source F _))
    rw [mfderiv_eq_fderiv,ℓ.hasFDerivAt.fderiv] at H
    exact ContinuousLinearMap.ext fun a => (DFunLike.congr_fun H a).trans
      (congrArg ℓ (chart_self _ _))
  have dd : D E ℝ (φ ∘ f) x (mlieBracket IX U V x) =
      D F ℝ φ (f x) (D E F f x (mlieBracket IX U V x)) :=
    DFunLike.congr_fun (mfderiv_comp x (hc.self_of_nhds.mdifferentiableAt (by simp))
      ((hf x).mdifferentiableAt (by simp))) _
  have a := derivative_commutator (U := U) (V := V) (hc.self_of_nhds.comp x (hf x)) hU hV
  have b := derivative_commutator (U := Z) (V := T) hc.self_of_nhds hZ hT
  erw [moving_derivative C T V hf hC hT hv k ht hc,moving_derivative A Z U hf hA hZ hu h hz hc,
      h.self_of_nhds,k.self_of_nhds,hz.self_of_nhds,ht.self_of_nhds,dd,d] at a
  erw [d] at b
  erw [map_add,map_sub]
  linear_combination -a + b

end NonlinearBKNMorphism.Coupling.Global
