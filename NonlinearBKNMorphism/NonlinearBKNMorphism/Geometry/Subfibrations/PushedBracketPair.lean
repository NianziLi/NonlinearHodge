import NonlinearBKNMorphism.Geometry.Subfibrations.PushedBracket

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Filter VectorField NonlinearBKNMorphism.Coupling.Associated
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

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A horizontal field and a Hamiltonian field may have unrelated
coefficient spaces. Put both into their direct sum. -/
theorem pushed_bracket₂ (A : (t : Y) → B →ₗ[ℝ] TangentSpace IY t)
    (C : (t : Y) → W →ₗ[ℝ] TangentSpace IY t)
    {v : X → W} {U V : (t : X) → TangentSpace IX t}
    (hf : ContMDiff IX IY ∞ f)
    (hU : ContMDiffAt IX (ModelWithCorners.tangent IX) ∞
      (fun z => (⟨z,U z⟩ : TX)) x)
    (hV : ContMDiffAt IX (ModelWithCorners.tangent IX) ∞
      (fun z => (⟨z,V z⟩ : TX)) x)
    (hA : ∀ b, ContMDiffAt IY (ModelWithCorners.tangent IY) ∞
      (fun z => (⟨z,A z b⟩ : TY)) (f x))
    (hC : ∀ b, ContMDiffAt IY (ModelWithCorners.tangent IY) ∞
      (fun z => (⟨z,C z b⟩ : TY)) (f x))
    (hu : ContMDiffAt IX L ∞ u x) (hv : ContMDiffAt IX 𝓘(ℝ,W) ∞ v x)
    (h : ∀ᶠ y in 𝓝 x, D E F f y (U y) = A (f y) (u y))
    (k : ∀ᶠ y in 𝓝 x, D E F f y (V y) = C (f y) (v y)) :
    D E F f x (mlieBracket IX U V x) =
      C (f x) (D E W v x (U x)) - A (f x) (D E B u x (V x)) +
        mlieBracket IY (fun z => A z (u x)) (fun z => C z (v x)) (f x) := by
  let i := ContinuousLinearMap.inl ℝ B W
  let j := ContinuousLinearMap.inr ℝ B W
  let P := LinearMap.fst ℝ B W
  let Q := LinearMap.snd ℝ B W
  let a y := (A y).comp P
  let c y := (C y).comp Q
  have hh := pushed_bracket a c (f := f) (x := x) (U := U) (V := V)
    (u := i ∘ u) (v := j ∘ v) hf hU hV (fun b => hA (P b)) (fun b => hC (Q b))
    ((i.contDiff.contMDiff _).comp x hu) ((j.contDiff.contMDiff _).comp x hv) h k
  have hi := mfderiv_comp x (i.differentiableAt (x := u x)).mdifferentiableAt
    (hu.mdifferentiableAt (by simp))
  have hj := mfderiv_comp x (j.differentiableAt (x := v x)).mdifferentiableAt
    (hv.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,i.hasFDerivAt.fderiv] at hi
  rw [mfderiv_eq_fderiv,j.hasFDerivAt.fderiv] at hj
  unfold D at hh
  erw [hi,hj] at hh
  exact hh

end NonlinearBKNMorphism.Coupling.Global
