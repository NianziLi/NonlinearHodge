import NonlinearBKNMorphism.Geometry.Coupling.MomentBracket
import NonlinearBKNMorphism.Geometry.Correspondence.FundamentalLie

/-!
# Lie brackets with moving coefficients along a map

When a pushed field is a member of a linear family on the target,
the derivative of its varying coefficient is the entire discrepancy
from the bracket computed with frozen coefficients.
-/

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

/-- Differentiate the pairing of a smooth family of functionals with
a moving coefficient. The family is tested on fixed vectors. -/
theorem varying_pair {A : X → B →L[ℝ] ℝ}
    (hA : ∀ b, ContMDiffAt IX IR ∞ (fun z => A z b) x)
    (hu : ContMDiffAt IX L ∞ u x) (a : E) :
    D E ℝ (fun z => A z (u z)) x a =
      A x (D E B u x a) + D E ℝ (fun z => A z (u x)) x a := by
  have ha : ContMDiffAt IX 𝓘(ℝ,B →L[ℝ] ℝ) ∞ A x := by
    rw [contMDiffAt_iff_source,contMDiffWithinAt_iff_contDiffWithinAt,
      contDiffWithinAt_clm_apply]
    intro b
    exact contMDiffWithinAt_iff_contDiffWithinAt.mp (contMDiffAt_iff_source.mp (hA b))
  let e := chartAt E x
  have hx := mem_chart_source E x
  have hi := (mdifferentiable_chart (I := IX) x).symm.mdifferentiableAt (e.map_source hx)
  have hd : DifferentiableAt ℝ (A ∘ e.symm) (e x) :=
    (MDifferentiableAt.comp (g := A) (e x)
      (by rw [e.left_inv hx]; exact ha.mdifferentiableAt (by simp)) hi).differentiableAt
  have hv : DifferentiableAt ℝ (u ∘ e.symm) (e x) :=
    (MDifferentiableAt.comp (g := u) (e x)
      (by rw [e.left_inv hx]; exact hu.mdifferentiableAt (by simp)) hi).differentiableAt
  have h₁ := coord_deriv ((ha.clm_apply hu).mdifferentiableAt (by simp)) a
  have h₂ := coord_deriv ((hA (u x)).mdifferentiableAt (by simp)) a
  have h₃ := coord_deriv (hu.mdifferentiableAt (by simp)) a
  refine h₁.symm.trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun b t => A x b + (t : ℝ)) h₃ h₂)
  change fderiv ℝ (fun z => (A ∘ e.symm) z ((u ∘ e.symm) z)) (e x) a =
    A x (fderiv ℝ (u ∘ e.symm) (e x) a) +
      fderiv ℝ (fun z => (A ∘ e.symm) z (u x)) (e x) a
  rw [fderiv_clm_apply hd hv,fderiv_clm_apply hd (differentiableAt_const _)]
  simp [Function.comp_apply,e.left_inv hx]

local notation "TY" => TangentBundle IY Y
local notation "TX" => TangentBundle IX X

private theorem pushed_derivative (A : (t : Y) → B →ₗ[ℝ] TangentSpace IY t)
    (V : (t : X) → TangentSpace IX t)
    (hf : ContMDiff IX IY ∞ f)
    (hA : ∀ b, ContMDiffAt IY (ModelWithCorners.tangent IY) ∞
      (fun z => (⟨z,A z b⟩ : TY)) (f x))
    (hu : ContMDiffAt IX L ∞ u x)
    (h : ∀ᶠ y in 𝓝 x, D E F f y (V y) = A (f y) (u y))
    {φ : Y → ℝ} (hφ : ∀ᶠ z in 𝓝 (f x), ContMDiffAt IY IR ∞ φ z) (a : E) :
    D E ℝ (fun z => D E ℝ (φ ∘ f) z (V z)) x a =
      D F ℝ φ (f x) (A (f x) (D E B u x a)) +
      D F ℝ (fun z => D F ℝ φ z (A z (u x))) (f x) (D E F f x a) := by
  let K : Y → B →L[ℝ] ℝ := fun y =>
    (D F ℝ φ y).comp ((show B →ₗ[ℝ] F from A y).toContinuousLinearMap)
  have hk (b : B) : ContMDiffAt IY IR ∞ (fun z => K z b) (f x) :=
    smooth_action_at (T := fun z => A z b) hφ.self_of_nhds (hA b)
  have e : (fun z => D E ℝ (φ ∘ f) z (V z)) =ᶠ[𝓝 x] fun z => K (f z) (u z) := by
    filter_upwards [h,(hf x).continuousAt.eventually hφ] with z hz hφ'
    have d := mfderiv_comp z (hφ'.mdifferentiableAt (by simp))
      ((hf z).mdifferentiableAt (by simp))
    exact (DFunLike.congr_fun d (V z)).trans (congrArg (D F ℝ φ (f z)) hz)
  have d := mfderiv_comp x ((hk (u x)).mdifferentiableAt (by simp))
    ((hf x).mdifferentiableAt (by simp))
  exact (DFunLike.congr_fun (e.mfderiv_eq (I := IX) (I' := IR)) a).trans
    ((varying_pair (A := K ∘ f) (fun b => (hk b).comp x (hf x)) hu a).trans
      (congrArg (fun t : ℝ => K (f x) (D E B u x a) + t) (DFunLike.congr_fun d a)))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Bracket formula along a smooth map. The two families can be
different, as for the mixed term in the Higgs pseudocurvature. -/
theorem pushed_bracket (A C : (t : Y) → B →ₗ[ℝ] TangentSpace IY t)
    {U V : (t : X) → TangentSpace IX t}
    (hf : ContMDiff IX IY ∞ f)
    (hU : ContMDiffAt IX (ModelWithCorners.tangent IX) ∞
      (fun z => (⟨z,U z⟩ : TX)) x)
    (hV : ContMDiffAt IX (ModelWithCorners.tangent IX) ∞
      (fun z => (⟨z,V z⟩ : TX)) x)
    (hA : ∀ b, ContMDiffAt IY (ModelWithCorners.tangent IY) ∞
      (fun z => (⟨z,A z b⟩ : TY)) (f x))
    (hC : ∀ b, ContMDiffAt IY (ModelWithCorners.tangent IY) ∞
      (fun z => (⟨z,C z b⟩ : TY)) (f x))
    (hu : ContMDiffAt IX L ∞ u x) (hv : ContMDiffAt IX L ∞ v x)
    (h : ∀ᶠ y in 𝓝 x, D E F f y (U y) = A (f y) (u y))
    (k : ∀ᶠ y in 𝓝 x, D E F f y (V y) = C (f y) (v y)) :
    D E F f x (mlieBracket IX U V x) =
      C (f x) (D E B v x (U x)) - A (f x) (D E B u x (V x)) +
        mlieBracket IY (fun z => A z (u x)) (fun z => C z (v x)) (f x) := by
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
  have b := derivative_commutator (U := fun z => A z (u x)) (V := fun z => C z (v x))
    hc.self_of_nhds (hA _) (hC _)
  erw [pushed_derivative C V hf hC hv k hc,pushed_derivative A U hf hA hu h hc,
      h.self_of_nhds,k.self_of_nhds,dd,d] at a
  erw [d] at b
  erw [map_add,map_sub]
  linear_combination -a + b

end NonlinearBKNMorphism.Coupling.Global
